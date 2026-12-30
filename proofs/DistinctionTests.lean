import Std

/-!
What can a family of readings distinguish? The indices, cases and values
may each be empty. Variables x and y may denote the same case. Inequality
of values means refutation of their equality. It is decidable for bits.

Frames.determines_iff_hits uses classical reasoning. Here we isolate the
step from a refutation of agreement to a test where two readings differ.
We distinguish an existential statement in Prop from a test returned as data.
-/
namespace DistinctionTests

variable {X I V Z : Type}

def Agree (read : X → I → V) (x y : X) : Prop := ∀ i, read x i = read y i

def Apart (read : X → I → V) (x y : X) : Prop := ∃ i, read x i ≠ read y i

section Evidence
variable {read : X → I → V} {x y : X}

theorem Apart.ne (h : Apart read x y) : x ≠ y := by
  obtain ⟨i, diff⟩ := h
  exact fun same => diff (congrArg (fun u => read u i) same)

theorem Apart.not_agree (h : Apart read x y) : ¬ Agree read x y := by
  obtain ⟨i, diff⟩ := h
  exact fun same => diff (same i)

theorem Apart.symm (h : Apart read x y) : Apart read y x := by
  obtain ⟨i, diff⟩ := h
  exact ⟨i, fun eq => diff eq.symm⟩

/-- One comparison at the witnessing test suffices for cotransitivity. -/
theorem Apart.cotrans (h : Apart read x y) (z : X)
    (cmp : ∀ i, Decidable (read x i = read z i)) :
    Apart read x z ∨ Apart read z y := by
  obtain ⟨i, diff⟩ := h
  cases cmp i with
  | isFalse ne => exact .inl ⟨i, ne⟩
  | isTrue eq => exact .inr ⟨i, fun e => diff (eq.trans e)⟩

/-- Make function extensionality explicit. Lean's funext supplies ext.
    The consumer has access to the entire profile, with no runtime bound. -/
theorem Agree.postprocess (h : Agree read x y)
    (ext : ∀ u v : I → V, (∀ i, u i = v i) → u = v)
    (f : (I → V) → Z) : f (read x) = f (read y) :=
  congrArg f (ext _ _ h)

theorem no_apart_of_subsingleton [Subsingleton X] (r : X → I → V) (a b : X) :
    ¬ Apart r a b :=
  fun h => h.ne (Subsingleton.elim _ _)

theorem empty_tests (r : X → Empty → V) (a b : X) : Agree r a b ∧ ¬ Apart r a b :=
  ⟨fun i => Empty.elim i, fun ⟨i, _⟩ => Empty.elim i⟩

/-- Even when different tests produce different outputs, the outputs
    may depend only on the test. Inequality of cases alone is insufficient. -/
theorem constant_hides (v : I → V) :
    false ≠ true ∧ Agree (fun (_ : Bool) => v) false true ∧
      ¬ Apart (fun (_ : Bool) => v) false true :=
  ⟨Bool.false_ne_true, fun _ => rfl, fun ⟨_, diff⟩ => diff rfl⟩

/-- Stability of each equality suffices here. No search over I is used. -/
theorem not_agree_iff_not_not_apart
    (stable : ∀ i, (¬ ¬ read x i = read y i) → read x i = read y i) :
    (¬ Agree read x y) ↔ ¬ ¬ Apart read x y :=
  ⟨fun refute miss => refute (fun i => stable i (fun ne => miss ⟨i, ne⟩)),
   fun nn same => nn (fun h => h.not_agree same)⟩

end Evidence

section Finite
variable (read : X → I → V) (x y : X)

/-- The left branch carries the index as data. The right branch certifies
    agreement only on the supplied list. -/
def Scan (tests : List I) : Type :=
  PSum {i : I // i ∈ tests ∧ read x i ≠ read y i}
    (∀ i, i ∈ tests → read x i = read y i)

/-- Compare just the relevant readings. No equality procedure for cases or
    indices, global equality procedure for values, or default index is used. -/
def scan (tests : List I)
    (cmp : ∀ i, i ∈ tests → Decidable (read x i = read y i)) :
    Scan read x y tests :=
  match tests with
  | [] => .inr (fun _ h => nomatch h)
  | i :: tail =>
    match cmp i (.head _) with
    | .isFalse diff => .inl ⟨i, .head _, diff⟩
    | .isTrue eq =>
      match scan tail (fun j hj => cmp j (.tail _ hj)) with
      | .inl ⟨j, hj, diff⟩ => .inl ⟨j, .tail _ hj, diff⟩
      | .inr rest => .inr (by
        intro j hj
        cases hj with
        | head => exact eq
        | tail _ h => exact rest j h)

/-- Sufficiency can be weaker than listing every index. For an exhaustive
    list with cover : ∀ i, i ∈ tests, supply fun h i => h i (cover i). -/
def finiteWitness (tests : List I)
    (cmp : ∀ i, i ∈ tests → Decidable (read x i = read y i))
    (sufficient : (∀ i, i ∈ tests → read x i = read y i) → Agree read x y)
    (refute : ¬ Agree read x y) : {i : I // i ∈ tests ∧ read x i ≠ read y i} :=
  match scan read x y tests cmp with
  | .inl witness => witness
  | .inr same => False.elim (refute (sufficient same))

theorem finite_apart_iff (tests : List I)
    (cover : ∀ i, i ∈ tests)
    (cmp : ∀ i, i ∈ tests → Decidable (read x i = read y i)) :
    Apart read x y ↔ ¬ Agree read x y := by
  refine ⟨Apart.not_agree, fun refute => ?_⟩
  let i := finiteWitness read x y tests cmp (fun h j => h j (cover j)) refute
  exact ⟨i.val, i.property.2⟩

end Finite

/- The following principles are propositions being compared, never
   assumptions accepted without proof. The reversals encode any decidable
   predicate as the difference between two Boolean profiles. -/

def MarkovOn (I : Type) : Prop :=
  ∀ (p : I → Prop), DecidablePred p → (¬ ¬ ∃ i, p i) → ∃ i, p i

def Extraction (I : Type) : Prop :=
  ∀ (X : Type) (read : X → I → Bool) (x y : X), ¬ Agree read x y → Apart read x y

def OmniscienceOn (I : Type) : Prop :=
  ∀ (p : I → Prop), DecidablePred p → (∀ i, ¬ p i) ∨ ∃ i, p i

def Dichotomy (I : Type) : Prop :=
  ∀ (X : Type) (read : X → I → Bool) (x y : X), Agree read x y ∨ Apart read x y

private def encode (p : I → Prop) [DecidablePred p] : Bool → I → Bool
  | false, _ => false
  | true, i => decide (p i)

private theorem encode_agree (p : I → Prop) [DecidablePred p] :
    Agree (encode p) false true ↔ ∀ i, ¬ p i :=
  ⟨fun h i => of_decide_eq_false (h i).symm, fun h i => (decide_eq_false (h i)).symm⟩

private theorem encode_apart (p : I → Prop) [DecidablePred p] :
    Apart (encode p) false true ↔ ∃ i, p i := by
  constructor
  · rintro ⟨i, diff⟩
    exact ⟨i, Decidable.not_not.mp (fun no => diff (decide_eq_false no).symm)⟩
  · rintro ⟨i, yes⟩
    exact ⟨i, fun eq => Bool.false_ne_true (eq.trans (decide_eq_true yes))⟩

/-- For I = Nat the exact principle is Markov's principle for decidable
    predicates. This equivalence neither assumes nor proves the principle. -/
theorem extraction_iff_markov (I : Type) : Extraction I ↔ MarkovOn I := by
  constructor
  · intro extract p dec nn
    apply (encode_apart p).mp
    apply extract Bool (encode p) false true
    exact fun same => nn (fun ⟨i, yes⟩ => (encode_agree p).mp same i yes)
  · intro mp X read x y refute
    apply mp (fun i => read x i ≠ read y i) (fun _ => inferInstance)
    exact (not_agree_iff_not_not_apart (fun _ => Decidable.not_not.mp)).mp refute

/-- Asking for agreement or a differing index without the refutation
    corresponds, for I = Nat, to the limited principle of omniscience. -/
theorem dichotomy_iff_omniscience (I : Type) : Dichotomy I ↔ OmniscienceOn I := by
  constructor
  · intro classify p dec
    exact (classify Bool (encode p) false true).imp
      (encode_agree p).mp (encode_apart p).mp
  · intro omni X read x y
    rcases omni (fun i => read x i ≠ read y i) (fun _ => inferInstance) with same | diff
    · exact .inl (fun i => Decidable.not_not.mp (same i))
    · exact .inr diff

theorem dichotomy_implies_extraction (classify : Dichotomy I) : Extraction I := by
  intro X read x y refute
  exact (classify X read x y).resolve_left refute

private theorem upper_bound (tests : List Nat) :
    ∃ n, ∀ i, i ∈ tests → i < n := by
  induction tests with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons k tail ih =>
    obtain ⟨n, bound⟩ := ih
    refine ⟨(k + n).succ, ?_⟩
    intro i listed
    apply Nat.lt_succ_of_le
    cases listed with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (Nat.le_of_lt (bound i h)) (Nat.le_add_left _ _)

/-- Even local dependence on finitely many readings at the all-false
    profile rules out a correct decision on every stream. Other profiles
    need not share a query bound or use the same tests. -/
theorem no_finite_decision (verdict : (Nat → Bool) → Bool) (tests : List Nat)
    (locality : ∀ stream, (∀ i, i ∈ tests → stream i = false) →
      verdict stream = verdict (fun _ => false)) :
    ¬ ∀ stream, verdict stream = true ↔ ∃ i, stream i = true := by
  intro correct
  obtain ⟨n, bound⟩ := upper_bound tests
  let signal := fun i => decide (i = n)
  have same := locality signal (fun i h => decide_eq_false (Nat.ne_of_lt (bound i h)))
  have yes := (correct signal).mpr ⟨n, decide_eq_true rfl⟩
  obtain ⟨_, impossible⟩ := (correct (fun _ => false)).mp (same.symm.trans yes)
  exact Bool.false_ne_true impossible

end DistinctionTests
