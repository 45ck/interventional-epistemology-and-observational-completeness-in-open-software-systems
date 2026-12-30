import Std

/-!
# Consequence, models and the exact finite-premise boundary

A context is a predicate on a fixed type of formulas. There are no prescribed
connectives or valuations. Models here are sets of formulas. All equalities of
predicates are stated pointwise, so the proofs need no extensionality axioms.

A rule has one conclusion and an arbitrary set of premises. This permits
infinitary rules until the section on finite character. None of the existence
claims asserts that a basis is computable, finite in number, or minimal.
-/

namespace Consequence

universe u
variable {α : Type u}

abbrev Context (α : Type u) := α → Prop
abbrev Family (α : Type u) := Context α → Prop
abbrev Rules (α : Type u) := Context α → Context α

def Below (X Y : Context α) : Prop := ∀ a, X a → Y a

structure IsClosure (C : Rules α) : Prop where
  extensive : ∀ X, Below X (C X)
  monotone : ∀ X Y, Below X Y → Below (C X) (C Y)
  idempotent : ∀ X, Below (C (C X)) (C X)

-- Extensivity supplies the reverse inclusion at each fixed point.
def Closed (C : Rules α) (X : Context α) : Prop := Below (C X) X

def Semantic (M : Family α) (X : Context α) (a : α) : Prop :=
  ∀ Y, M Y → Below X Y → Y a

theorem semantic_isClosure (M : Family α) : IsClosure (Semantic M) where
  extensive _ a ha _ _ h := h a ha
  monotone _ _ h _ ha Y hY k := ha Y hY (fun b hb => k b (h b hb))
  idempotent _ _ ha Y hY h := ha Y hY (fun _ hb => hb Y hY h)

/-- The least closed extension is itself one of the test models. -/
theorem representation {C : Rules α} (h : IsClosure C) (X : Context α) (a : α) :
    C X a ↔ Semantic (Closed C) X a :=
  ⟨fun ha Y hY k => hY a (h.monotone X Y k a ha),
   fun hall => hall (C X) (h.idempotent X) (h.extensive X)⟩

theorem closure_iff_representation (C : Rules α) :
    IsClosure C ↔ ∀ X a, C X a ↔ Semantic (Closed C) X a := by
  refine ⟨fun h => representation h, fun rep => ?_⟩
  constructor
  · exact fun X a ha => (rep X a).mpr (fun Y _ k => k a ha)
  · exact fun X Y k a ha => (rep Y a).mpr (fun Z hZ h =>
      (rep X a).mp ha Z hZ (fun b hb => h b (k b hb)))
  · exact fun X a ha => (rep X a).mpr (fun Y hY h =>
      (rep (C X) a).mp ha Y hY (fun b hb => (rep X b).mp hb Y hY h))

theorem countermodel_iff {C : Rules α} (h : IsClosure C) (X : Context α) (a : α) :
    ¬ C X a ↔ ∃ Y, Closed C Y ∧ Below X Y ∧ ¬ Y a := by
  refine ⟨fun hn => ⟨C X, h.idempotent X, h.extensive X, hn⟩, ?_⟩
  exact fun ⟨Y, hY, k, hn⟩ ha => hn ((representation h X a).mp ha Y hY k)

/-- Arbitrary intersections, including the empty one (the full context).
Pointwise equivalence allows any presentation of the intersection. -/
def Moore (M : Family α) : Prop :=
  ∀ S : Family α, (∀ Y, S Y → M Y) →
    ∀ X, (∀ a, X a ↔ ∀ Y, S Y → Y a) → M X

theorem closed_moore {C : Rules α} (h : IsClosure C) : Moore (Closed C) := by
  intro S hS X hx a ha
  exact (hx a).mpr (fun Y hY => hS Y hY a
    (h.monotone X Y (fun b hb => (hx b).mp hb Y hY) a ha))

/-- Which families are exactly the models of their induced consequence? -/
theorem moore_iff (M : Family α) :
    Moore M ↔ ∀ X, M X ↔ Closed (Semantic M) X := by
  constructor
  · intro h X
    refine ⟨fun hx a ha => ha X hx (fun _ hb => hb), fun hx => ?_⟩
    exact h (fun Y => M Y ∧ Below X Y) (fun _ hy => hy.left) X
      (fun a => ⟨fun ha _ hy => hy.right a ha,
        fun ha => hx a (fun Y hy k => ha Y ⟨hy, k⟩)⟩)
  · intro h S hS X k
    exact (h X).mpr (closed_moore (semantic_isClosure M) S
      (fun Y hy => (h Y).mp (hS Y hy)) X k)

/-- Intersect on the consequence side to retain just the common entailments.
An empty collection gives the consequence that entails every formula. -/
theorem common_isClosure {ι : Sort _} (C : ι → Rules α) (h : ∀ i, IsClosure (C i)) :
    IsClosure (fun X a => ∀ i, C i X a) where
  extensive X a ha i := (h i).extensive X a ha
  monotone X Y k a ha i := (h i).monotone X Y k a (ha i)
  idempotent X a ha i := (h i).idempotent X a
    ((h i).monotone _ _ (fun _ hb => hb i) a (ha i))

/-! ## Single-conclusion implications -/

def Models (R : Rules α) (Y : Context α) : Prop :=
  ∀ P a, R P a → Below P Y → Y a

/-- Well-founded rule trees. A node may have infinitely many children. -/
inductive Derives (R : Rules α) (X : Context α) : α → Prop where
  | premise {a} : X a → Derives R X a
  | fire {P a} : R P a → (∀ b, P b → Derives R X b) → Derives R X a

theorem empty_rule {R : Rules α} {a : α} (h : R (fun _ => False) a) (X : Context α) :
    Derives R X a :=
  .fire h (fun _ hb => False.elim hb)

theorem derivations_model (R : Rules α) (X : Context α) : Models R (Derives R X) :=
  fun _ _ r hp => .fire r hp

theorem derivation_iff (R : Rules α) (X : Context α) (a : α) :
    Derives R X a ↔ Semantic (Models R) X a := by
  constructor
  · intro d Y hY k
    induction d with
    | premise ha => exact k _ ha
    | fire r _ ih => exact hY _ _ r ih
  · exact fun hall => hall (Derives R X) (derivations_model R X)
      (fun _ hb => .premise hb)

theorem derivation_isClosure (R : Rules α) : IsClosure (Derives R) := by
  constructor
  · exact fun _ _ ha => .premise ha
  · exact fun X Y k a ha => (derivation_iff R X a).mp ha _ (derivations_model R Y)
      (fun b hb => .premise (k b hb))
  · exact fun X a ha => (derivation_iff R _ a).mp ha _ (derivations_model R X)
      (fun _ hb => hb)

theorem models_iff_closed (R : Rules α) (Y : Context α) :
    Models R Y ↔ Closed (Derives R) Y :=
  ⟨fun h a d => (derivation_iff R Y a).mp d Y h (fun _ hb => hb),
   fun h _ a r k => h a (.fire r (fun b hb => .premise (k b hb)))⟩

/-- Rule sets are interchangeable exactly when they accept the same models. -/
theorem same_models_iff (R S : Rules α) :
    (∀ Y, Models R Y ↔ Models S Y) ↔
    (∀ X a, Derives R X a ↔ Derives S X a) := by
  constructor
  · intro h X a
    exact ⟨fun d => (derivation_iff S X a).mpr (fun Y hy k =>
        (derivation_iff R X a).mp d Y ((h Y).mpr hy) k),
      fun d => (derivation_iff R X a).mpr (fun Y hy k =>
        (derivation_iff S X a).mp d Y ((h Y).mp hy) k)⟩
  · intro h Y
    exact ⟨fun hy => (models_iff_closed S Y).mpr (fun a d =>
        (models_iff_closed R Y).mp hy a ((h Y a).mpr d)),
      fun hy => (models_iff_closed R Y).mpr (fun a d =>
        (models_iff_closed S Y).mp hy a ((h Y a).mp d))⟩

/-- Taking all valid implications as rules recovers the original closure. -/
theorem canonical_basis {C : Rules α} (h : IsClosure C) (X : Context α) (a : α) :
    Derives C X a ↔ C X a := by
  refine ⟨fun d => ?_, fun ha => .fire ha (fun _ hb => .premise hb)⟩
  exact (derivation_iff C X a).mp d (C X)
    (fun P b r k => h.idempotent X b (h.monotone P (C X) k b r)) (h.extensive X)

/-- For the enumeration of Moore families, checking model membership for
every candidate context suffices for every premise/conclusion query. -/
theorem basis_test {M : Family α} (h : Moore M) (R : Rules α) :
    (∀ Y, Models R Y ↔ M Y) ↔
    (∀ X a, Derives R X a ↔ Semantic M X a) := by
  constructor
  · intro e X a
    exact ⟨fun d Y hy k => (derivation_iff R X a).mp d Y ((e Y).mpr hy) k,
      fun d => (derivation_iff R X a).mpr (fun Y hy k => d Y ((e Y).mp hy) k)⟩
  · intro e Y
    exact ⟨fun hy => ((moore_iff M).mp h Y).mpr (fun a d =>
        (models_iff_closed R Y).mp hy a ((e Y a).mpr d)),
      fun hy => (models_iff_closed R Y).mpr (fun a d =>
        ((moore_iff M).mp h Y).mp hy a ((e Y a).mp d))⟩

/-! ## Finite character -/

def Members (xs : List α) : Context α := fun a => a ∈ xs

def FinitePremises (R : Rules α) : Prop :=
  ∀ P a, R P a → ∃ xs : List α, ∀ b, P b ↔ Members xs b

def Compact (C : Rules α) : Prop :=
  ∀ X a, C X a → ∃ xs : List α, Below (Members xs) X ∧ C (Members xs) a

theorem append_below {xs ys : List α} {X : Context α}
    (hx : Below (Members xs) X) (hy : Below (Members ys) X) :
    Below (Members (xs ++ ys)) X := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    intro a ha
    cases ha with
    | head => exact hx x (.head _)
    | tail _ ht => exact ih (fun b hb => hx b (.tail _ hb)) a ht

/-- Collect finitely many witnesses without any choice principle. -/
theorem collect_support {R : Rules α} {X : Context α} (ps : List α)
    (h : ∀ p, p ∈ ps → ∃ xs, Below (Members xs) X ∧ Derives R (Members xs) p) :
    ∃ ys, Below (Members ys) X ∧ Below (Members ps) (Derives R (Members ys)) := by
  induction ps with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · intro _ ha
      cases ha
    · intro _ ha
      cases ha
  | cons p ps ih =>
    obtain ⟨xs, hx, dx⟩ := h p (.head _)
    obtain ⟨ys, hy, dy⟩ := ih (fun q hq => h q (.tail _ hq))
    refine ⟨xs ++ ys, append_below hx hy, ?_⟩
    intro q hq
    cases hq with
    | head =>
      exact (derivation_isClosure R).monotone (Members xs) _
        (fun _ hb => List.mem_append_left ys hb) p dx
    | tail _ ht =>
      exact (derivation_isClosure R).monotone (Members ys) _
        (fun _ hb => List.mem_append_right xs hb) q (dy q ht)

theorem finite_rules_compact {R : Rules α} (hf : FinitePremises R) :
    Compact (Derives R) := by
  intro X a d
  induction d with
  | @premise a ha =>
    refine ⟨[a], ?_, .premise (.head _)⟩
    intro b hb
    cases hb with
    | head => exact ha
    | tail _ ht => cases ht
  | @fire P a r _ ih =>
    obtain ⟨ps, e⟩ := hf P a r
    obtain ⟨ys, hy, dy⟩ := collect_support (R := R) (X := X) ps
      (fun p hp => ih p ((e p).mpr hp))
    exact ⟨ys, hy, .fire r (fun p hp => dy p ((e p).mp hp))⟩

/-- A finite-premise presentation exists exactly for closures of finite
character. The set of rules may itself still be infinite. -/
theorem compact_iff_finite_premise_basis {C : Rules α} (h : IsClosure C) :
    Compact C ↔ ∃ R, FinitePremises R ∧ ∀ X a, Derives R X a ↔ C X a := by
  constructor
  · intro hc
    let R : Rules α := fun P a => (∃ xs, ∀ b, P b ↔ Members xs b) ∧ C P a
    refine ⟨R, fun _ _ r => r.left, fun X a => ⟨fun d => ?_, fun ha => ?_⟩⟩
    · exact (derivation_iff R X a).mp d (C X)
        (fun P b r k => h.idempotent X b (h.monotone P (C X) k b r.right))
        (h.extensive X)
    · obtain ⟨xs, hx, hxs⟩ := hc X a ha
      exact .fire (P := Members xs) ⟨⟨xs, fun _ => Iff.rfl⟩, hxs⟩
        (fun b hb => .premise (hx b hb))
  · rintro ⟨R, hf, e⟩ X a ha
    obtain ⟨xs, hx, d⟩ := finite_rules_compact hf X a ((e X a).mpr ha)
    exact ⟨xs, hx, (e _ a).mp d⟩

/-! ## A closure which has no presentation by finite-premise rules -/

/-- The one extra implication takes all positive numbers as premises
and zero as conclusion. All other memberships stay as they were. -/
def Limit (X : Context Nat) (a : Nat) : Prop :=
  X a ∨ (a = 0 ∧ ∀ n : Nat, X (n + 1))

theorem positive_nonzero (n : Nat) : n + 1 ≠ 0 := by
  intro h
  cases h

theorem limit_isClosure : IsClosure Limit where
  extensive _ _ ha := .inl ha
  monotone _ _ h _ ha :=
    ha.elim (fun hx => .inl (h _ hx)) (fun k => .inr ⟨k.left, fun n => h _ (k.right n)⟩)
  idempotent _ _ ha :=
    ha.elim (fun hx => hx) (fun k => .inr ⟨k.left, fun n =>
      (k.right n).elim (fun hn => hn) (fun hn => False.elim (positive_nonzero n hn.left))⟩)

theorem list_bound (xs : List Nat) : ∃ k : Nat, ∀ a, a ∈ xs → a ≤ k := by
  induction xs with
  | nil => exact ⟨0, by intro _ ha; cases ha⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨x + k, ?_⟩
    intro a ha
    cases ha with
    | head => exact Nat.le_add_right x k
    | tail _ ht => exact Nat.le_trans (hk a ht) (Nat.le_add_left k x)

theorem limit_not_compact : ¬ Compact Limit := by
  intro hc
  obtain ⟨xs, hpos, hzero⟩ := hc (fun n => n ≠ 0) 0
    (.inr ⟨rfl, positive_nonzero⟩)
  obtain ⟨k, hk⟩ := list_bound xs
  exact hzero.elim (fun hz => hpos 0 hz rfl)
    (fun h => Nat.not_succ_le_self k (hk _ (h.right k)))

theorem limit_no_finite_premise_rules :
    ¬ ∃ R, FinitePremises R ∧ ∀ X a, Derives R X a ↔ Limit X a :=
  fun h => limit_not_compact ((compact_iff_finite_premise_basis limit_isClosure).mpr h)

end Consequence
