import Std

/- One extra actuator may update one fixed system wire. Only that wire
   and the wires to its right in (x,y,z) can be read. No hidden scratch
   state is available. The actuator cannot touch or see the meter. -/
namespace Actuator

structure System where
  x : Bool
  y : Bool
  z : Bool
deriving DecidableEq

inductive Gate where
  | X (k : Fin 16)
  | Y (k : Fin 4)
  | Z (k : Fin 2)
deriving DecidableEq

def bitX (k : Fin 16) (y z : Bool) := k.val.testBit (2*y.toNat + z.toNat)
def bitY (k : Fin 4) (z : Bool) := k.val.testBit z.toNat
def bitZ (k : Fin 2) := k.val.testBit 0

def applyGate (g : Gate) (s : System) : System :=
  match g with
  | .X k => {s with x := s.x ^^ bitX k s.y s.z}
  | .Y k => {s with y := s.y ^^ bitY k s.z}
  | .Z k => {s with z := s.z ^^ bitZ k}

-- For each fixed tail, the only reversible unary Boolean updates
-- are identity and complement. The value on false selects which.
theorem reversible_iff (f : Bool → Bool) :
    (∀ a b, f a = f b → a = b) ↔ (∀ b, f b = (b ^^ f false)) := by
  constructor
  · intro inj b
    have ne : f false ≠ f true := fun e => Bool.false_ne_true (inj _ _ e)
    cases b
    · simp
    · cases h : f false <;> cases k : f true <;> simp_all
  · intro form a b eq
    rw [form a, form b] at eq
    cases a <;> cases b <;> cases h : f false <;> simp_all

theorem maskX (f : Bool → Bool → Bool) :
    ∃ k : Fin 16, ∀ y z, bitX k y z = f y z := by
  refine ⟨Fin.ofNat' 16 ((f false false).toNat + 2*(f false true).toNat + 4*(f true false).toNat + 8*(f true true).toNat), ?_⟩
  cases a : f false false <;> cases b : f false true <;>
    cases c : f true false <;> cases d : f true true <;>
    simp only [Bool.forall_bool, a,b,c,d] <;> decide

theorem maskY (f : Bool → Bool) : ∃ k : Fin 4, ∀ z, bitY k z = f z := by
  refine ⟨Fin.ofNat' 4 ((f false).toNat + 2*(f true).toNat), ?_⟩
  cases a : f false <;> cases b : f true <;>
    simp only [Bool.forall_bool, a,b] <;> decide

theorem completeX (f : Bool → Bool → Bool → Bool)
    (h : ∀ y z a b, f a y z = f b y z → a = b) :
    ∃ k : Fin 16, ∀ x y z, f x y z = (x ^^ bitX k y z) := by
  obtain ⟨k,hk⟩ := maskX (f false)
  refine ⟨k, fun x y z => ?_⟩
  rw [hk]
  exact (reversible_iff (fun a => f a y z)).mp (h y z) x

theorem completeY (f : Bool → Bool → Bool)
    (h : ∀ z a b, f a z = f b z → a = b) :
    ∃ k : Fin 4, ∀ y z, f y z = (y ^^ bitY k z) := by
  obtain ⟨k,hk⟩ := maskY (f false)
  refine ⟨k, fun y z => ?_⟩
  rw [hk]
  exact (reversible_iff (fun a => f a z)).mp (h z) y

theorem completeZ (f : Bool → Bool) (h : ∀ a b, f a = f b → a = b) :
    ∃ k : Fin 2, ∀ z, f z = (z ^^ bitZ k) := by
  have existsK : ∃ k : Fin 2, bitZ k = f false := by
    cases f false
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨k,hk⟩ := existsK
  exact ⟨k, fun z => by rw [hk]; exact (reversible_iff f).mp h z⟩

theorem involution (g : Gate) (s : System) : applyGate g (applyGate g s) = s := by
  cases g <;> simp [applyGate, Bool.xor_assoc]

def catalogue : List Gate :=
  (List.finRange 16).map Gate.X ++ (List.finRange 4).map Gate.Y ++
    (List.finRange 2).map Gate.Z

theorem listed (g : Gate) : g ∈ catalogue := by
  cases g with
  | X k => revert k; decide
  | Y k => revert k; decide
  | Z k => revert k; decide

def table (g : Gate) :=
  [applyGate g ⟨false,false,false⟩, applyGate g ⟨false,false,true⟩,
   applyGate g ⟨false,true,false⟩,  applyGate g ⟨false,true,true⟩,
   applyGate g ⟨true,false,false⟩,  applyGate g ⟨true,false,true⟩,
   applyGate g ⟨true,true,false⟩,   applyGate g ⟨true,true,true⟩]

theorem tables_iff (g h : Gate) : table g = table h ↔ ∀ s, applyGate g s = applyGate h s := by
  constructor
  · intro eq s
    simp only [table, List.cons.injEq] at eq
    obtain ⟨x,y,z⟩ := s
    obtain ⟨a,b,c,d,e,f,i,j,_⟩ := eq
    cases x <;> cases y <;> cases z <;> assumption
  · intro agree
    simp only [table, agree]

set_option maxRecDepth 4096 in
theorem cardinalities :
    catalogue.length = 22 ∧ (catalogue.map table).eraseDups.length = 20 := by
  decide

abbrev Op := Option Gate

def step (a : Op) (p : Bool × System) : Bool × System :=
  match a with
  | none => (p.1 ^^ p.2.x, p.2)
  | some g => (p.1, applyGate g p.2)

def run (w : List Op) (p : Bool × System) := w.foldl (fun s a => step a s) p

def MeasuresAnd (w : List Op) :=
  ∀ s : System, run w (false,s) = (s.y && s.z, s)

def D : Op := some (.X 8)

theorem clean_and (m : Bool) (s : System) :
    run [none,D,none,D] (m,s) = (m ^^ (s.y && s.z),s) := by
  obtain ⟨x,y,z⟩ := s
  revert m x y z
  decide

def flip (s : System) : System := {s with x := !s.x}

theorem flip_commutes (g : Gate) (s : System) :
    applyGate g (flip s) = flip (applyGate g s) := by
  cases g <;> simp [applyGate, flip]

-- Test x=false and its complement with y=z=true. A single R sees
-- complementary readings. With two R instructions, restoring all
-- wires allows no net change between the two meter readings.
theorem no_three (a b c : Op) : ¬ MeasuresAnd [a,b,c] := by
  intro h
  let s : System := ⟨false,true,true⟩
  have u := h s
  have v := h (flip s)
  change run [a,b,c] (false,s) = (true,s) at u
  change run [a,b,c] (false,flip s) = (true,flip s) at v
  cases a <;> cases b <;> cases c <;>
    simp [run,step,flip_commutes,Prod.mk.injEq] at u v
  · exact u.1 (congrArg System.x u.2.symm)
  · simpa [flip, u.1] using v.1
  · simpa [flip, u.1] using v.1

-- An identity operation allows padding any shorter word to three
-- operations. This lower bound even permits different gates per step.
def idle : Op := some (.Z 0)

theorem idle_step (s : Bool × System) : step idle s = s := by
  simp [step, idle, applyGate, bitZ]

theorem minimum_four (w : List Op) (h : MeasuresAnd w) : 4 ≤ w.length := by
  cases w with
  | nil =>
    exact False.elim (no_three idle idle idle (by simpa [MeasuresAnd,run,idle_step] using h))
  | cons a rest =>
    cases rest with
    | nil =>
      exact False.elim (no_three idle idle a (by simpa [MeasuresAnd,run,idle_step] using h))
    | cons b rest =>
      cases rest with
      | nil =>
        exact False.elim (no_three idle a b (by simpa [MeasuresAnd,run,idle_step] using h))
      | cons c rest =>
        cases rest with
        | nil => exact False.elim (no_three a b c h)
        | cons _ _ => simp

-- The original system operations A, B and C are masks X 12, Y 2
-- and Z 1 respectively. R is represented by none.
theorem base_ops (s : System) :
    applyGate (.X 12) s = {s with x := s.x ^^ s.y} ∧
    applyGate (.Y 2) s = {s with y := s.y ^^ s.z} ∧
    applyGate (.Z 1) s = {s with z := !s.z} := by
  obtain ⟨x,y,z⟩ := s
  revert x y z
  decide

theorem optimal : MeasuresAnd [none,D,none,D] ∧
    ∀ w, MeasuresAnd w → [none,D,none,D].length ≤ w.length := by
  refine ⟨fun s => ?_, minimum_four⟩
  simpa using clean_and false s

end Actuator
