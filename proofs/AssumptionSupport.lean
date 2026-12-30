import Std

/-!
# Discovering which assumptions suffice

A configuration records exactly the assumptions enabled in one run. An
inventory supplies the finite universe. Its completeness is a hypothesis.
Acceptance is upward closed when enabling more assumptions preserves success.
The extraction algorithm needs a decision procedure for the property. The
certificate theorem instead takes only the two lists of observed rows.
-/
namespace AssumptionSupport

abbrev Config (α : Type) := α → Bool
abbrev Property (α : Type) := Config α → Prop

structure Inventory (α : Type) where
  atoms : List α
  exhaustive : ∀ a, a ∈ atoms

variable {α : Type} {P Q : Property α} {S T R : Config α}

def Included (S T : Config α) : Prop := ∀ a, S a = true → T a = true
local infix:50 " ⊑ " => Included

theorem Included.refl (S : Config α) : S ⊑ S := fun _ h => h

theorem Included.trans (h : S ⊑ T) (k : T ⊑ R) : S ⊑ R :=
  fun a ha => k a (h a ha)

theorem Included.antisymm (h : S ⊑ T) (k : T ⊑ S) : S = T :=
  funext fun a => Bool.eq_iff_iff.mpr ⟨h a, k a⟩

def Upward (P : Property α) : Prop := ∀ {S T}, S ⊑ T → P S → P T

/-- Minimal under inclusion. Different minimal sets may have different sizes. -/
def Minimal (P : Property α) (S : Config α) : Prop :=
  P S ∧ ∀ T, T ⊑ S → P T → S ⊑ T

theorem minimal_iff_of_iff (same : ∀ X, P X ↔ Q X) :
    Minimal P S ↔ Minimal Q S :=
  ⟨fun h => ⟨(same _).mp h.1, fun T sub ht => h.2 T sub ((same _).mpr ht)⟩,
   fun h => ⟨(same _).mpr h.1, fun T sub ht => h.2 T sub ((same _).mp ht)⟩⟩

section Extraction

variable [DecidableEq α]

def remove (S : Config α) (a : α) : Config α := fun b => S b && decide (b ≠ a)

/-- Try removing each listed assumption. Duplicates in the list are harmless. -/
def prune (P : Property α) [DecidablePred P] : List α → Config α → Config α
  | [], S => S
  | a :: xs, S => prune P xs (if P (remove S a) then remove S a else S)

variable [DecidablePred P]

-- After processing xs, every surviving member of xs is required inside the result.
private theorem prune_spec (mono : Upward P) (xs : List α) (ok : P S) :
    prune P xs S ⊑ S ∧ P (prune P xs S) ∧
      ∀ T, T ⊑ prune P xs S → P T → ∀ a ∈ xs, prune P xs S a = true → T a = true := by
  induction xs generalizing S with
  | nil => exact ⟨Included.refl _, ok, fun _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons a xs ih =>
    rw [prune]
    split
    · rename_i keep
      obtain ⟨sub, yes, fixed⟩ := ih keep
      refine ⟨sub.trans (fun b hb => (Bool.and_eq_true_iff.mp hb).1), yes, ?_⟩
      intro T smaller ht b hb survives
      rcases List.mem_cons.mp hb with rfl | mem
      · have impossible := of_decide_eq_true (Bool.and_eq_true_iff.mp (sub _ survives)).2
        exact False.elim (impossible rfl)
      · exact fixed T smaller ht b mem survives
    · rename_i fail
      obtain ⟨sub, yes, fixed⟩ := ih ok
      refine ⟨sub, yes, ?_⟩
      intro T smaller ht b hb survives
      rcases List.mem_cons.mp hb with rfl | mem
      · apply Decidable.byContradiction
        intro missing
        apply fail
        apply mono _ ht
        intro c hc
        exact Bool.and_eq_true_iff.mpr
          ⟨sub c (smaller c hc), decide_eq_true (fun eq => missing (eq ▸ hc))⟩
      · exact fixed T smaller ht b mem survives

theorem prune_minimal (U : Inventory α) (mono : Upward P) (ok : P S) :
    prune P U.atoms S ⊑ S ∧ Minimal P (prune P U.atoms S) := by
  obtain ⟨sub, yes, fixed⟩ := prune_spec mono U.atoms ok
  exact ⟨sub, yes, fun T smaller ht a => fixed T smaller ht a (U.exhaustive a)⟩

theorem accepts_iff_contains_support (U : Inventory α) (mono : Upward P) (S : Config α) :
    P S ↔ ∃ M, Minimal P M ∧ M ⊑ S := by
  constructor
  · intro ok
    obtain ⟨sub, least⟩ := prune_minimal U mono ok
    exact ⟨_, least, sub⟩
  · rintro ⟨M, least, sub⟩
    exact mono sub least.1

/-- An assumption is necessary if present in every successful configuration.
When success is impossible this universal statement holds vacuously. -/
def Necessary (P : Property α) (a : α) : Prop := ∀ S, P S → S a = true

theorem necessary_iff_every_support (U : Inventory α) (mono : Upward P) (a : α) :
    Necessary P a ↔ ∀ M, Minimal P M → M a = true := by
  refine ⟨fun h M hm => h M hm.1, ?_⟩
  intro all S ok
  obtain ⟨M, least, sub⟩ := (accepts_iff_contains_support U mono S).mp ok
  exact sub a (all M least)

end Extraction

def complement (S : Config α) : Config α := fun a => !S a

theorem complement_reverses (sub : S ⊑ T) : complement T ⊑ complement S :=
  fun a absent => Bool.not_eq.mpr (fun ha => Bool.not_eq.mp absent (sub a ha))

/-- With all assumptions outside B enabled, acceptance fails. -/
def Blocks (P : Property α) (B : Config α) : Prop := ¬ P (complement B)

theorem blocks_upward (mono : Upward P) : Upward (Blocks P) :=
  fun sub blocked ok => blocked (mono (complement_reverses sub) ok)

def Hits (F : Property α) (B : Config α) : Prop :=
  ∀ M, F M → ∃ a, M a = true ∧ B a = true

section Duality

variable [DecidableEq α] [DecidablePred P]

theorem blocks_iff_hits (U : Inventory α) (mono : Upward P) (B : Config α) :
    Blocks P B ↔ Hits (Minimal P) B := by
  constructor
  · intro blocked M least
    by_cases h : ∃ a ∈ U.atoms, M a = true ∧ B a = true
    · obtain ⟨a, _, witness⟩ := h
      exact ⟨a, witness⟩
    · apply False.elim
      apply blocked
      apply mono _ least.1
      intro a ha
      exact Bool.not_eq.mpr (fun hb => h ⟨a, U.exhaustive a, ha, hb⟩)
  · intro hits ok
    obtain ⟨M, least, sub⟩ := (accepts_iff_contains_support U mono _).mp ok
    obtain ⟨a, ha, hb⟩ := hits M least
    exact Bool.not_eq.mp (sub a ha) hb

theorem minimal_blocker_iff_minimal_hitting_set (U : Inventory α) (mono : Upward P)
    (B : Config α) :
    Minimal (Blocks P) B ↔ Minimal (Hits (Minimal P)) B :=
  minimal_iff_of_iff (blocks_iff_hits U mono)

end Duality

/-- Removing a single assumption from the full inventory tests its necessity. -/
theorem necessary_iff_singleton_blocks [DecidableEq α] (mono : Upward P) (a : α) :
    Necessary P a ↔ Blocks P (fun b => decide (b = a)) := by
  constructor
  · intro necessary ok
    exact Bool.not_eq.mp (necessary _ ok) (decide_eq_true rfl)
  · intro blocked S ok
    apply Decidable.byContradiction
    intro missing
    apply blocked
    apply mono _ ok
    intro b hb
    exact Bool.not_eq.mpr (fun eq => missing ((of_decide_eq_true eq) ▸ hb))

instance decidableBlocks (P : Property α) [DecidablePred P] : DecidablePred (Blocks P) :=
  fun B => inferInstanceAs (Decidable (¬ P (complement B)))

theorem complement_complement (S : Config α) : complement (complement S) = S :=
  funext fun _ => Bool.not_not _

theorem blocks_twice (P : Property α) [DecidablePred P] (S : Config α) :
    Blocks (Blocks P) S ↔ P S := by
  unfold Blocks
  rw [complement_complement]
  exact ⟨Decidable.byContradiction, fun ok fail => fail ok⟩

/-- The reverse duality recovers supports from the minimal blockers. -/
theorem minimal_support_iff_minimal_hitting_set [DecidableEq α] [DecidablePred P]
    (U : Inventory α) (mono : Upward P)
    (S : Config α) :
    Minimal P S ↔ Minimal (Hits (Minimal (Blocks P))) S :=
  (minimal_iff_of_iff (blocks_twice P)).symm.trans
    (minimal_blocker_iff_minimal_hitting_set U (blocks_upward mono) S)

/-! ## Identification from partial observations

The least completion accepts exactly what the positive observations force.
The greatest completion accepts everything the negative observations permit.
Both must agree with the supplied rows for the data to be consistent.
-/

structure Observations (α : Type) where
  positive : List (Config α)
  negative : List (Config α)

variable {D : Observations α}

def Consistent (D : Observations α) : Prop :=
  ∀ A ∈ D.positive, ∀ B ∈ D.negative, ¬ A ⊑ B

def Lower (D : Observations α) (X : Config α) : Prop := ∃ A ∈ D.positive, A ⊑ X

def ForcedNo (D : Observations α) (X : Config α) : Prop := ∃ B ∈ D.negative, X ⊑ B

def Upper (D : Observations α) (X : Config α) : Prop := ¬ ForcedNo D X

def Covered (D : Observations α) : Prop := ∀ X, Lower D X ∨ ForcedNo D X

structure Completes (D : Observations α) (P : Property α) : Prop where
  upward : Upward P
  accepts : ∀ A ∈ D.positive, P A
  rejects : ∀ B ∈ D.negative, ¬ P B

/-- Existence matters. Contradictory rows do not identify a property. -/
def Unique (D : Observations α) : Prop :=
  ∃ P, Completes D P ∧ ∀ Q, Completes D Q → ∀ X, P X ↔ Q X

theorem Completes.consistent (h : Completes D P) : Consistent D :=
  fun A ha B hb sub => h.rejects B hb (h.upward sub (h.accepts A ha))

theorem Completes.bounds (h : Completes D P) (X : Config α) :
    (Lower D X → P X) ∧ (P X → Upper D X) := by
  constructor
  · rintro ⟨A, ha, sub⟩
    exact h.upward sub (h.accepts A ha)
  · rintro ok ⟨B, hb, sub⟩
    exact h.rejects B hb (h.upward sub ok)

theorem lower_completes (h : Consistent D) : Completes D (Lower D) where
  upward := by
    rintro S T sub ⟨A, ha, le⟩
    exact ⟨A, ha, le.trans sub⟩
  accepts A ha := ⟨A, ha, Included.refl _⟩
  rejects := by
    rintro B hb ⟨A, ha, sub⟩
    exact h A ha B hb sub

theorem upper_completes (h : Consistent D) : Completes D (Upper D) where
  upward := by
    rintro S T sub ok ⟨B, hb, le⟩
    exact ok ⟨B, hb, sub.trans le⟩
  accepts := by
    rintro A ha ⟨B, hb, sub⟩
    exact h A ha B hb sub
  rejects B hb ok := ok ⟨B, hb, Included.refl _⟩

/-- One pair of rivals disagrees at every uncovered configuration simultaneously. -/
theorem rivals_at_gap (h : Consistent D) (gap : ¬ (Lower D S ∨ ForcedNo D S)) :
    Completes D (Lower D) ∧ Completes D (Upper D) ∧ ¬ Lower D S ∧ Upper D S :=
  ⟨lower_completes h, upper_completes h, fun yes => gap (.inl yes), fun no => gap (.inr no)⟩

private def testSub (U : Inventory α) (A B : Config α) : Decidable (A ⊑ B) :=
  decidable_of_iff (∀ a ∈ U.atoms, A a = true → B a = true)
    ⟨fun h a => h a (U.exhaustive a), fun h a _ => h a⟩

/-- No finite inventory is needed for the logical equivalence itself.
    The two extremal completions agree pointwise, even on an infinite
    domain. This need not furnish an effective test. -/
theorem unique_iff_bounds_coincide (D : Observations α) :
    Unique D ↔ Consistent D ∧ ∀ X, Upper D X → Lower D X := by
  constructor
  · rintro ⟨P, hp, only⟩
    have h := hp.consistent
    exact ⟨h, fun X hx => (only _ (lower_completes h) X).mp
      ((only _ (upper_completes h) X).mpr hx)⟩
  · rintro ⟨h, same⟩
    refine ⟨_, lower_completes h, ?_⟩
    intro Q hq X
    exact ⟨(hq.bounds X).1, fun hx => same X ((hq.bounds X).2 hx)⟩

/-- Splitting a verdict into an explicit positive or negative alternative
    only needs a decision for the negative region at the queried point. -/
theorem coverage_of_decidable_failure (D : Observations α)
    (decideNo : DecidablePred (ForcedNo D)) :
    Unique D ↔ Consistent D ∧ Covered D := by
  refine (unique_iff_bounds_coincide D).trans ?_
  constructor
  · rintro ⟨h, same⟩
    refine ⟨h, fun X => ?_⟩
    cases decideNo X with
    | isTrue hn => exact Or.inr hn
    | isFalse hn => exact Or.inl (same X hn)
  · rintro ⟨h, covered⟩
    exact ⟨h, fun X hx => (covered X).resolve_right hx⟩

theorem unique_iff_consistent_and_covered (U : Inventory α) (D : Observations α) :
    Unique D ↔ Consistent D ∧ Covered D := by
  apply coverage_of_decidable_failure
  intro X
  letI : DecidablePred (fun B => X ⊑ B) := testSub U X
  unfold ForcedNo
  infer_instance

/-- The positive boundary consists of minimal supports. The negative boundary
consists of the complements of minimal blockers, i.e. maximal failures. -/
def BoundaryObserved (D : Observations α) (P : Property α) : Prop :=
  (∀ M, Minimal P M → M ∈ D.positive) ∧
  (∀ B, Minimal (Blocks P) B → complement B ∈ D.negative)

/-- Given a fitting property, observing every boundary row is both necessary
and sufficient for identification. Extra observations may be redundant. -/
theorem unique_iff_boundary_observed [DecidableEq α] [DecidablePred P]
    (U : Inventory α) (fit : Completes D P) :
    Unique D ↔ BoundaryObserved D P := by
  rw [unique_iff_consistent_and_covered U]
  constructor
  · rintro ⟨_, covered⟩
    constructor
    · intro M hm
      obtain ⟨A, ha, sub⟩ := (covered M).resolve_right ((fit.bounds M).2 hm.1)
      have eq := sub.antisymm (hm.2 A sub (fit.accepts A ha))
      exact eq ▸ ha
    · intro B hb
      have fail : ¬ Lower D (complement B) := fun yes => hb.1 ((fit.bounds _).1 yes)
      obtain ⟨N, hn, sub⟩ := (covered _).resolve_left fail
      have smaller := complement_reverses sub
      rw [complement_complement] at smaller
      have blocked : Blocks P (complement N) := by
        unfold Blocks
        rw [complement_complement]
        exact fit.rejects N hn
      have eq := smaller.antisymm (hb.2 _ smaller blocked)
      rw [← eq, complement_complement]
      exact hn
  · rintro ⟨positive, negative⟩
    refine ⟨fit.consistent, ?_⟩
    intro X
    by_cases ok : P X
    · obtain ⟨M, hm, sub⟩ := (accepts_iff_contains_support U fit.upward X).mp ok
      exact .inl ⟨M, positive M hm, sub⟩
    · have blocked : Blocks P (complement X) := by
        unfold Blocks
        rw [complement_complement]
        exact ok
      obtain ⟨B, hb, sub⟩ :=
        (accepts_iff_contains_support U (blocks_upward fit.upward) _).mp blocked
      have le := complement_reverses sub
      rw [complement_complement] at le
      exact .inr ⟨_, negative B hb, le⟩

end AssumptionSupport
