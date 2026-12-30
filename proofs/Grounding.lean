import Std

/- Each enabled rule concludes one claim from premises. A base rule has
   no claim premises. Its external assumptions have already been checked
   by the enabled predicate. This is a positive rule language. -/
namespace Grounding

universe u v
variable {C : Type u} {R : Type v}

structure System (C : Type u) (R : Type v) where
  enabled : R → Prop
  needs : R → C → Prop
  output : R → C

variable (G : System C R)
abbrev Claims (C : Type u) := C → Prop
def Sub (s t : Claims C) := ∀ i, s i → t i
def step (s : Claims C) (i : C) :=
  ∃ r, G.enabled r ∧ G.output r = i ∧ Sub (G.needs r) s

theorem mono {s t : Claims C} (h : Sub s t) : Sub (step G s) (step G t) := by
  rintro x ⟨r, hr, eq, pre⟩
  exact ⟨r, hr, eq, fun i hi => h i (pre i hi)⟩

-- A genuine derivation recursively supplies its premises.
inductive Derived : C → Prop where
  | fire (r : R) (active : G.enabled r)
      (supported : ∀ i, G.needs r i → Derived i) : Derived (G.output r)

/-- Any collection closed under all enabled rules includes every derivation. -/
theorem least {s : Claims C} (closed : Sub (step G s) s) :
    Sub (Derived G) s := by
  intro i h
  induction h with
  | fire r active _ ih => exact closed _ ⟨r, active, rfl, ih⟩

theorem fixed (i : C) : Derived G i ↔ step G (Derived G) i := by
  constructor
  · rintro ⟨r, h, hs⟩
    exact ⟨r, h, rfl, hs⟩
  · rintro ⟨r, h, rfl, hs⟩
    exact .fire r h hs

def iterate (seed : Claims C) : Nat → Claims C
  | 0 => seed
  | n+1 => step G (iterate seed n)

theorem lower_bound (n : Nat) : Sub (iterate G (fun _ => False) n) (Derived G) := by
  induction n with
  | zero => exact fun _ h => False.elim h
  | succ n ih => exact fun i h => (fixed G i).mpr (mono G ih i h)

/-- The implementation checks the fixed point before reporting success.
    This result needs only the measured stopping condition, no size bound. -/
theorem checked_lower (n : Nat)
    (stopped : Sub (iterate G (fun _ => False) (n+1)) (iterate G (fun _ => False) n))
    (i : C) : iterate G (fun _ => False) n i ↔ Derived G i :=
  ⟨lower_bound G n i, least G stopped i⟩

theorem upper_bound {s : Claims C} (supported : Sub s (step G s)) (n : Nat) :
    Sub s (iterate G (fun _ => True) n) := by
  induction n with
  | zero => exact fun _ _ => True.intro
  | succ n ih => exact fun i h => mono G ih i (supported i h)

theorem checked_upper (n : Nat)
    (stopped : Sub (iterate G (fun _ => True) n) (iterate G (fun _ => True) (n+1)))
    (i : C) : iterate G (fun _ => True) n i ↔ ∃ s, Sub s (step G s) ∧ s i := by
  constructor
  · exact fun h => ⟨_, stopped, h⟩
  · rintro ⟨s, hs, h⟩
    exact upper_bound G hs n i h

/-- Even infinitely many mutual endorsements cannot start a derivation
    if every enabled rule needs at least one previously grounded claim. -/
theorem no_anchor (h : ∀ r, G.enabled r → ∃ i, G.needs r i) (i : C) :
    ¬ Derived G i := by
  apply least G (s := fun _ => False) _ i
  rintro _ ⟨r, active, _, pre⟩
  obtain ⟨j, hj⟩ := h r active
  exact pre j hj

end Grounding
