import Std

/-!
# A binary test for Boolean expressiveness

The only leaves are input projections. A gate may read the same argument
twice. There is no bound on term size and there are no free constants.
We first derive all positive arities from one binary term, then bound
the finite search for that term independently of the repertoire.
-/
namespace BooleanBasis

abbrev Gate := Bool → Bool → Bool
abbrev Inputs (n : Nat) := Fin n → Bool
abbrev Fn (n : Nat) := Inputs n → Bool
abbrev Repertoire := Gate → Prop

inductive Expressible (Op : Repertoire) {n : Nat} : Fn n → Prop
  | proj (i : Fin n) : Expressible Op (fun x => x i)
  | app {o : Gate} {f g : Fn n} (ho : Op o) (hf : Expressible Op f)
      (hg : Expressible Op g) : Expressible Op (fun x => o (f x) (g x))

def nand (a b : Bool) := !(a && b)
def nandRow : Fn 2 := fun x => nand (x 0) (x 1)
def Complete (Op : Repertoire) : Prop :=
  ∀ n : Nat, 0 < n → ∀ f : Fn n, Expressible Op f

variable {Op : Repertoire} {m n : Nat} {f g : Fn n}

theorem Expressible.substitute {t : Fn m} (ht : Expressible Op t)
    (args : Fin m → Fn n) (ok : ∀ i, Expressible Op (args i)) :
    Expressible Op (fun x => t (fun i => args i x)) := by
  induction ht with
  | proj i => exact ok i
  | app ho _ _ l r => exact .app ho l r

theorem nand_apply (h : Expressible Op nandRow)
    (hf : Expressible Op f) (hg : Expressible Op g) :
    Expressible Op (fun x => nand (f x) (g x)) := by
  let args (i : Fin 2) := if i = 0 then f else g
  have ok (i : Fin 2) : Expressible Op (args i) := by
    unfold args
    split <;> assumption
  exact h.substitute args ok

/-- Use one existing input to produce true, then negate it for false. -/
theorem constant (h : Expressible Op nandRow) (i : Fin n) (b : Bool) :
    Expressible Op (fun _ : Inputs n => b) := by
  have p : Expressible Op (fun x : Inputs n => x i) := .proj i
  have one : Expressible Op (fun _ : Inputs n => true) := by
    have eq : (fun x : Inputs n => nand (x i) (nand (x i) (x i))) =
        (fun _ => true) := by
      funext x
      cases x i <;> rfl
    exact eq ▸ nand_apply h p (nand_apply h p p)
  cases b
  · exact nand_apply h one one
  · exact one

theorem branch (h : Expressible Op nandRow) {c : Fn n}
    (hc : Expressible Op c) (hf : Expressible Op f) (hg : Expressible Op g) :
    Expressible Op (fun x => if c x then f x else g x) := by
  have eq : (fun x => nand (nand (c x) (f x)) (nand (nand (c x) (c x)) (g x))) =
      (fun x => if c x then f x else g x) := by
    funext x
    cases c x <;> cases f x <;> cases g x <;> rfl
  exact eq ▸ nand_apply h (nand_apply h hc hf) (nand_apply h (nand_apply h hc hc) hg)

private def cons (b : Bool) (tail : Inputs m) : Inputs (m + 1) :=
  Fin.cases (motive := fun _ => Bool) b tail

private theorem rebuild (x : Inputs (m + 1)) :
    cons (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Split on one bit at a time. Keep the original input available even
    when all bits of the truth table have been fixed along this path. -/
theorem decision_tree (h : Expressible Op nandRow) (seed : Fin n)
    (t : Fn m) (v : Fin m → Fin n) :
    Expressible Op (fun x : Inputs n => t (fun i => x (v i))) := by
  induction m with
  | zero =>
    have eq : (fun x : Inputs n => t (fun i => x (v i))) = (fun _ => t Fin.elim0) := by
      funext x
      exact congrArg t (funext fun i => Fin.elim0 i)
    rw [eq]
    exact constant h seed _
  | succ m ih =>
    let sub (b : Bool) := fun y : Inputs m => t (cons b y)
    let rest (i : Fin m) := v i.succ
    have step := branch h (.proj (v 0)) (ih (sub true) rest) (ih (sub false) rest)
    have eq : (fun x : Inputs n => if x (v 0) then sub true (fun i => x (rest i))
        else sub false (fun i => x (rest i))) = (fun x => t (fun i => x (v i))) := by
      funext x
      have e := congrArg t (rebuild (fun i => x (v i)))
      cases hx : x (v 0) <;> rw [hx] at e <;> exact e
    exact eq ▸ step

theorem complete_iff_nand : Complete Op ↔ Expressible Op nandRow := by
  constructor
  · exact fun all => all 2 (by decide) nandRow
  · intro h k pos t
    exact decision_tree h ⟨0, pos⟩ t id

/-- The positive arity restriction is necessary. Every term has a leaf. -/
theorem no_nullary {t : Fn 0} (ht : Expressible Op t) : False := by
  induction ht with
  | proj i => exact Fin.elim0 i
  | app _ _ _ l _ => exact l

/-! ## Searching the binary rows

Round zero contains the two projections. Each round retains previous
rows and applies every available gate to every ordered pair of old rows.
-/

def Layer (Op : Repertoire) : Nat → Fn 2 → Prop
  | 0, r => ∃ i : Fin 2, r = (fun x => x i)
  | k + 1, r => Layer Op k r ∨
      ∃ (o : Gate) (s t : Fn 2), Op o ∧ Layer Op k s ∧ Layer Op k t ∧
        r = (fun x => o (s x) (t x))

variable {k : Nat} {r : Fn 2}

theorem layer_sound (hr : Layer Op k r) : Expressible Op r := by
  induction k generalizing r with
  | zero =>
    obtain ⟨i, rfl⟩ := hr
    exact .proj i
  | succ k ih =>
    rcases hr with old | ⟨_, _, _, ho, left, right, rfl⟩
    · exact ih old
    · exact .app ho (ih left) (ih right)

private theorem layer_proj (i : Fin 2) : Layer Op k (fun x => x i) := by
  induction k with
  | zero => exact ⟨i, rfl⟩
  | succ k ih => exact Or.inl ih

/-- A round adding nothing is a certificate of closure under all terms. -/
theorem complete_at_fixed_point (stable : ∀ t, Layer Op (k+1) t → Layer Op k t)
    (hr : Expressible Op r) : Layer Op k r := by
  induction hr with
  | proj i => exact layer_proj i
  | app ho _ _ l u => exact stable _ (Or.inr ⟨_, _, _, ho, l, u, rfl⟩)

private def pair (a b : Bool) : Inputs 2 := cons a (fun _ => b)

private theorem pair_eta (x : Inputs 2) : pair (x 0) (x 1) = x := by
  funext i
  have cases2 : i = 0 ∨ i = 1 := by omega
  rcases cases2 with rfl | rfl <;> rfl

private def table (a b c d : Bool) : Fn 2 :=
  fun x => if x 0 then (if x 1 then d else c) else (if x 1 then b else a)

private def bits := [false, true]
private def rows : List (Fn 2) :=
  bits.flatMap fun a => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map (table a b c)

private theorem exhaustive (s : Fn 2) : s ∈ rows := by
  have bit (a : Bool) : a ∈ bits := by cases a <;> simp [bits]
  refine List.mem_flatMap.mpr ⟨s (pair false false), bit _,
    List.mem_flatMap.mpr ⟨s (pair false true), bit _,
      List.mem_flatMap.mpr ⟨s (pair true false), bit _,
        List.mem_map.mpr ⟨s (pair true true), bit _, ?_⟩⟩⟩⟩
  funext x
  have eq := congrArg s (pair_eta x)
  unfold table
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> rw [h₀, h₁] at eq <;> exact eq

-- Classical decisions are used only to count a predicate over the
-- sixteen rows. The repertoire need not be given as an executable list.
open scoped Classical in
private noncomputable def selected (P : Fn 2 → Prop) := rows.filter fun s => decide (P s)

private theorem mem_selected {P : Fn 2 → Prop} : r ∈ selected P ↔ P r := by
  simp only [selected, List.mem_filter, exhaustive, true_and, decide_eq_true_iff]

private theorem grows {P Q : Fn 2 → Prop} (incl : ∀ s, P s → Q s)
    (new : Q r) (fresh : ¬ P r) : (selected P).length < (selected Q).length := by
  classical
  have sub : (selected P).Sublist (selected Q) := by
    have eq : (selected Q).filter (fun s => decide (P s)) = selected P := by
      unfold selected
      rw [List.filter_filter]
      apply congrArg (fun p => rows.filter p)
      funext s
      by_cases h : P s
      · simp [h, incl s h]
      · simp [h]
    rw [← eq]
    exact List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro same
  have mem := mem_selected.mpr new
  rw [← sub.eq_of_length same] at mem
  exact fresh (mem_selected.mp mem)

private theorem two_seeds (Op : Repertoire) : 2 ≤ (selected (Layer Op 0)).length := by
  let first : Fn 2 → Prop := fun s => s = (fun x => x 0)
  have strict := grows (P := first) (Q := Layer Op 0)
    (fun _ eq => ⟨0, eq⟩) (layer_proj 1) (by
      intro h
      have impossible := congrFun h (pair false true)
      exact Bool.noConfusion impossible)
  have mem : (fun x : Inputs 2 => x 0) ∈ selected first := mem_selected.mpr rfl
  have pos := List.length_pos_of_mem mem
  omega

private def Covers (Op : Repertoire) (k : Nat) :=
  ∀ s, Expressible Op s → Layer Op k s

private theorem strict_before_closure (missing : ¬ Covers Op k) :
    (selected (Layer Op k)).length < (selected (Layer Op (k+1))).length := by
  have unstable : ¬ ∀ s, Layer Op (k+1) s → Layer Op k s :=
    fun stable => missing (fun _ => complete_at_fixed_point stable)
  obtain ⟨s, hs⟩ := Classical.not_forall.mp unstable
  obtain ⟨new, fresh⟩ := Classical.not_imp.mp hs
  exact grows (fun _ => Or.inl) new fresh

/-- At most fourteen strict expansions are possible from two distinct
    projections among sixteen rows. This bound need not be tight. -/
theorem layer_fourteen_iff : Layer Op 14 r ↔ Expressible Op r := by
  have bound (j : Nat) : Covers Op j ∨ 2 + j ≤ (selected (Layer Op j)).length := by
    induction j with
    | zero => exact Or.inr (two_seeds Op)
    | succ j ih =>
      by_cases done : Covers Op j
      · exact Or.inl (fun s hs => Or.inl (done s hs))
      · have prev := ih.resolve_left done
        have strict := strict_before_closure done
        right
        omega
  have full : Covers Op 14 := by
    apply Classical.byContradiction
    intro missing
    have before := (bound 14).resolve_left missing
    have strict := strict_before_closure missing
    have cap : (selected (Layer Op (14+1))).length ≤ rows.length :=
      List.length_filter_le _ _
    have size : rows.length = 16 := rfl
    omega
  exact ⟨layer_sound, full r⟩

theorem complete_iff_finite_search : Complete Op ↔ Layer Op 14 nandRow :=
  complete_iff_nand.trans layer_fourteen_iff.symm

/-- The singleton NAND repertoire succeeds. -/
theorem nand_alone : Complete (fun o => o = nand) :=
  complete_iff_nand.mpr (.app (o := nand) rfl (.proj 0) (.proj 1))

/-- A fixed bit shared by all gates survives every expression. Adding a
    free constant of the opposite value would invalidate this argument. -/
theorem incomplete_of_fixed_bit (b : Bool) (fixed : ∀ o, Op o → o b b = b) :
    ¬ Complete Op := by
  have pin (s : Fn 2) (hs : Expressible Op s) : s (fun _ => b) = b := by
    induction hs with
    | proj => rfl
    | app ho _ _ l r =>
      dsimp only
      rw [l, r]
      exact fixed _ ho
  intro h
  have impossible : nand b b = b := pin _ (complete_iff_nand.mp h)
  cases b <;> contradiction

end BooleanBasis
