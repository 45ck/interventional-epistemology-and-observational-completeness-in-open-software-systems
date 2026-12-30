import Lean

/- Extract proof obligations from the elaborated declarations of trusted
   local Lean files. Lean source can execute code. Only run this on files
   you would compile. A declaration is a conditional claim even when the
   kernel reports no global axioms. This tool does not certify the kernel. -/

open Lean Meta
namespace Dependencies

structure Entry where
  file : String
  line : Nat
  name : String
  projection : Bool
  axioms : Array String
  premises : Array String
  parameters : Array String
  proofFields : Array String
  deriving ToJson

def render (x : Expr) : MetaM String := do
  let d ← x.fvarId!.getDecl
  let label := if d.userName.isAnonymous || d.userName.isInternal then "_" else d.userName.toString
  return label ++ " : " ++ (← ppExpr d.type).pretty

def entries (file : String) : MetaM (Array Entry) := do
  let env ← getEnv
  let mut rows : Array Entry := #[]
  for (key, info) in env.checked.get.constants.map₂.toList do
    unless info.isTheorem do continue
    let loc ← findDeclarationRangesCore? key
    let name := (privateToUserName key).toString
    let deps := (← collectAxioms key).map Name.toString
    if deps.contains "sorryAx" then throwError "incomplete proof {key}"
    let (premises, parameters, proofFields) ← forallTelescope info.type fun xs _ => do
      let mut hypotheses := #[]
      let mut params := #[]
      let mut fields := #[]
      for x in xs do
        let text ← render x
        let ty ← inferType x
        if ← isProp ty then hypotheses := hypotheses.push text
        else params := params.push text
        -- Inspect one layer of directly named records. Report the fields
        -- offered by the signature, including fields this proof may avoid.
        let .const n _ := ty.getAppFn | continue
        unless isStructure env n do continue
        for field in getStructureFields env n do
          let some proj := getProjFnForField? env n field | continue
          if (env.find? proj).any (·.isTheorem) then
            fields := fields.push s!"{(← x.fvarId!.getDecl).userName} / {proj}"
      return (hypotheses, params, fields)
    rows := rows.push {
      file, name, premises, parameters, proofFields
      line := (loc.map (·.range.pos.line)).getD 0
      projection := env.isProjectionFn key
      axioms := deps.qsort (· < ·) }
  return rows.qsort fun x y => x.line < y.line || (x.line == y.line && x.name < y.name)

def inspect (file : String) : IO (Array Entry) := do
  let src ← IO.FS.readFile file
  let opts := (({} : Options).setBool `warningAsError true).setBool `Elab.async false
  let (env, ok) ← Elab.runFrontend src opts file (System.FilePath.mk file).fileStem.get!.toName
  unless ok do throw <| IO.userError s!"cannot elaborate {file}"
  let (rows, _, _) ← (entries file).toIO
    { fileName := file, fileMap := FileMap.ofString src, options := opts, maxHeartbeats := 0 }
    { env := env }
  if rows.isEmpty then throw <| IO.userError s!"no theorems found in {file}"
  return rows

end Dependencies

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw <| IO.userError "supply one or more trusted Lean proof files"
  initSearchPath (← findSysroot)
  let mut rows := #[]
  for file in files do
    rows := rows ++ (← Dependencies.inspect file)
  IO.println (Json.mkObj [("proofs", toJson rows)]).compress
