import Std

/-!
# Transfer of single-conclusion entailments between semantics

A semantics assigns a proposition to each valuation and formula. The two sides
may use different types of valuations. Premise sets may be infinite.

The criterion by positive theories, representative reduction and valuation
union are constructive. For the equivalent formulation using actual falsifying
valuations, double-negation elimination is an explicit parameter. The matching
valuation can depend on the conclusion. No global choice of matches is needed.
-/

namespace Transfer

universe u v w z
variable {F : Type u} {U : Type v} {V : Type w} {T : Type z}

abbrev Semantics (U : Type v) (F : Type u) := U → F → Prop

def Entails (A : Semantics U F) (X : F → Prop) (c : F) : Prop :=
  ∀ a, (∀ x, X x → A a x) → A a c

def Preserves (A : Semantics U F) (B : Semantics V F) : Prop :=
  ∀ X c, Entails A X c → Entails B X c

/-- At each target valuation, test the entire set of formulas true there.
Every other premise set true at that valuation is a subset of this one. -/
theorem theory_test (A : Semantics U F) (B : Semantics V F) :
    Preserves A B ↔ ∀ b c, Entails A (B b) c → B b c := by
  constructor
  · exact fun h b c k => h (B b) c k b (fun _ hx => hx)
  · exact fun h X c k b hb => h b c (fun a ha => k a (fun x hx => ha x (hb x hx)))

/-- The source valuation must respect every positive observation at b.
It can differ on formulas that are false there, except for c. -/
def Match (A : Semantics U F) (B : Semantics V F) (b : V) (c : F) : Prop :=
  ∃ a, (∀ x, B b x → A a x) ∧ ¬ A a c

def ReflectsFailures (A : Semantics U F) (B : Semantics V F) : Prop :=
  ∀ b c, ¬ B b c → Match A B b c

/-- A concrete failure of matching yields a separating sequent under
stability of source truth. Its premises are exactly the theory of b. -/
theorem separator_of_gap {A : Semantics U F} {B : Semantics V F} {b : V} {c : F}
    (stable : ∀ a, (¬ ¬ A a c) → A a c)
    (hb : ¬ B b c) (gap : ¬ Match A B b c) :
    Entails A (B b) c ∧ ¬ Entails B (B b) c :=
  ⟨fun a ha => stable a (fun hn => gap ⟨a, ha, hn⟩),
   fun h => hb (h b (fun _ hx => hx))⟩

/-- Local stability suffices. It is automatic for decidable propositions. -/
theorem transfer_iff_stable_match (A : Semantics U F) (B : Semantics V F)
    (sa : ∀ a c, (¬ ¬ A a c) → A a c)
    (sb : ∀ b c, (¬ ¬ B b c) → B b c)
    (sm : ∀ b c, (¬ ¬ Match A B b c) → Match A B b c) :
    Preserves A B ↔ ReflectsFailures A B := by
  constructor
  · intro h b c hb
    apply sm
    intro gap
    have sep := separator_of_gap (fun a => sa a c) hb gap
    exact sep.right (h _ _ sep.left)
  · intro h
    apply (theory_test A B).mpr
    intro b c k
    apply sb
    intro hb
    obtain ⟨a, ha, hn⟩ := h b c hb
    exact hn (k a ha)

theorem transfer_iff_match (dne : ∀ p : Prop, (¬ ¬ p) → p)
    (A : Semantics U F) (B : Semantics V F) :
    Preserves A B ↔ ReflectsFailures A B :=
  transfer_iff_stable_match A B (fun _ _ => dne _) (fun _ _ => dne _) (fun _ _ => dne _)

theorem transfer_iff_decidable_match (A : Semantics U F) (B : Semantics V F)
    (da : ∀ a c, Decidable (A a c))
    (db : ∀ b c, Decidable (B b c))
    (dm : ∀ b c, Decidable (Match A B b c)) :
    Preserves A B ↔ ReflectsFailures A B := by
  have stable : ∀ {p : Prop}, Decidable p → (¬ ¬ p) → p := by
    intro p d h
    cases d with
    | isTrue hp => exact hp
    | isFalse hn => exact False.elim (h hn)
  exact transfer_iff_stable_match A B (fun a c => stable (da a c))
    (fun b c => stable (db b c)) (fun b c => stable (dm b c))

theorem failure_iff_separator (dne : ∀ p : Prop, (¬ ¬ p) → p)
    (A : Semantics U F) (B : Semantics V F) :
    ¬ Preserves A B ↔ ∃ b c, Entails A (B b) c ∧ ¬ B b c := by
  constructor
  · intro h
    apply dne
    intro none
    exact h ((theory_test A B).mpr (fun b c k =>
      dne (B b c) (fun hn => none ⟨b, c, k, hn⟩)))
  · exact fun ⟨b, c, k, hn⟩ h => hn ((theory_test A B).mp h b c k)

/-! ## Comparing representatives of paired semantic functions -/

/-- Encode all premises by their image. This allows arbitrary collisions
between formulas with identical semantic behaviour on both sides. -/
theorem preserves_via_map
    {A : Semantics U F} {B : Semantics V F}
    {A' : Semantics U T} {B' : Semantics V T}
    (encode : F → T)
    (ha : ∀ a x, A a x ↔ A' a (encode x))
    (hb : ∀ b x, B b x ↔ B' b (encode x))
    (h : Preserves A' B') : Preserves A B := by
  intro X c k b hX
  let image : T → Prop := fun t => ∃ x, X x ∧ encode x = t
  have hi : Entails A' image (encode c) := by
    intro a hp
    exact (ha a c).mp (k a (fun x hx => (ha a x).mpr (hp _ ⟨x, hx, rfl⟩)))
  apply (hb b c).mpr
  apply h image (encode c) hi b
  rintro _ ⟨x, hx, rfl⟩
  exact (hb b x).mp (hX x hx)

/-- Decode each token to a formula. The tokens need only cover the paired
semantic functions. Duplicates and the choice of representatives do not matter. -/
theorem representatives_iff
    (A : Semantics U F) (B : Semantics V F) (encode : F → T) (decode : T → F)
    (ha : ∀ a x, A a x ↔ A a (decode (encode x)))
    (hb : ∀ b x, B b x ↔ B b (decode (encode x))) :
    Preserves A B ↔
      Preserves (fun a t => A a (decode t)) (fun b t => B b (decode t)) := by
  constructor
  · exact preserves_via_map decode (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  · exact preserves_via_map encode ha hb

/-- Combining the two collections of valuations keeps exactly the
entailments valid on both sides. -/
theorem union_iff (A : Semantics U F) (B : Semantics V F) (X : F → Prop) (c : F) :
    Entails (Sum.elim A B) X c ↔ Entails A X c ∧ Entails B X c := by
  constructor
  · exact fun k => ⟨fun a => k (.inl a), fun b => k (.inr b)⟩
  · intro h v
    cases v with
    | inl a => exact h.left a
    | inr b => exact h.right b

/-- Take two independent valuations, requiring acceptance at both.
The diagonal pair recovers every original counterexample. This includes
the two-bit Boolean matrix with coordinatewise operations and top designated. -/
theorem product_iff (A : Semantics U F) (X : F → Prop) (c : F) :
    Entails (fun v : U × U => fun p => A v.1 p ∧ A v.2 p) X c ↔ Entails A X c := by
  constructor
  · intro h a hx
    exact (h (a, a) (fun x h => ⟨hx x h, hx x h⟩)).1
  · intro h v hx
    exact ⟨h v.1 (fun x k => (hx x k).1), h v.2 (fun x k => (hx x k).2)⟩

end Transfer

/- Reverse direction. How strong is turning universal preservation into
   an actual matching countervaluation? Test it on just one formula.
   none accepts it. A second, rejecting valuation exists exactly if P.
   Both truth tests are decidable at each supplied valuation. -/
namespace Transfer

def probe (P : Prop) : Semantics (Option (PLift P)) Unit
  | none, _ => True
  | some _, _ => False

def reject : Semantics Unit Unit := fun _ _ => False

theorem probe_decidable (P : Prop) (a : Option (PLift P)) (c : Unit) :
    Nonempty (Decidable (probe P a c)) := by
  cases a
  · exact ⟨isTrue True.intro⟩
  · exact ⟨isFalse id⟩

theorem probe_preserves (P : Prop) : Preserves (probe P) reject ↔ ¬ ¬ P := by
  constructor
  · intro h np
    have src : Entails (probe P) (fun _ => False) () := by
      intro a _
      cases a with
      | none => exact True.intro
      | some w => exact (np w.down).elim
    exact h _ _ src () (fun _ no => no.elim)
  · intro nn X c src _ ok
    exact nn (fun p => src (some ⟨p⟩) (fun x hx => ok x hx))

theorem probe_matches (P : Prop) : ReflectsFailures (probe P) reject ↔ P := by
  constructor
  · intro h
    obtain ⟨a, _, fails⟩ := h () () id
    cases a with
    | none => exact (fails True.intro).elim
    | some w => exact w.down
  · intro p _ _ _
    exact ⟨some ⟨p⟩, fun _ h => h.elim, id⟩

/-- The uniform transformation has exactly the strength of DNE over
    constructive reasoning. It does not make each instance classical. -/
theorem uniform_matching_iff_dne :
    (∀ (U V F : Type) (A : Semantics U F) (B : Semantics V F),
      Preserves A B → ReflectsFailures A B) ↔ (∀ P : Prop, ¬ ¬ P → P) := by
  constructor
  · intro all P nn
    exact (probe_matches P).mp (all _ _ _ (probe P) reject ((probe_preserves P).mpr nn))
  · intro dne _ _ _ A B
    exact (transfer_iff_match dne A B).mp

end Transfer
