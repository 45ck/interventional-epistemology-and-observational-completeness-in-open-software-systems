import Std

/- W is a type of worlds. It may be empty. A designated world is
   an extra premise. No inhabitant of a world's domain is supplied
   by the definition of accessibility. -/
namespace ExistenceModal

variable {W : Type} (R : W → W → Prop)

def Here (D : W → Type) (w : W) := Nonempty (D w)
def Possible (D : W → Type) (w : W) := ∃ v, R w v ∧ Here D v
def Necessary (D : W → Type) (w : W) := ∀ v, R w v → Here D v
def Serial := ∀ w, ∃ v, R w v

theorem unpointed (none : W → False) (P : W → Prop) :
    (∀ w, P w) ∧ ¬ (∃ w, P w) :=
  ⟨fun w => (none w).elim, fun ⟨w,_⟩ => none w⟩

theorem empty_everywhere (w : W) :
    ¬ Here (fun _ => Empty) w ∧ ¬ Possible R (fun _ => Empty) w := by
  constructor
  · rintro ⟨x⟩
    exact nomatch x
  · rintro ⟨_, _, ⟨x⟩⟩
    exact nomatch x

/-- Choosing a valuation with an inhabited successor is equivalent
    to there being a successor. It says nothing about the given D. -/
theorem possible_for_some_family (w : W) :
    (∃ D, Possible R D w) ↔ ∃ v, R w v := by
  constructor
  · rintro ⟨_, v, edge, _⟩
    exact ⟨v,edge⟩
  · rintro ⟨v,edge⟩
    exact ⟨fun _ => Unit,v,edge,⟨()⟩⟩

/-- A pure frame condition cannot guarantee a populated successor
    across every domain assignment when an evaluation point exists. -/
theorem universal_possibility_iff :
    (∀ D w, Possible R D w) ↔ (W → False) := by
  exact ⟨fun h w => (empty_everywhere R w).2 (h _ w), fun h _ w => (h w).elim⟩

def singletonAt (x y : W) : Type := PLift (x = y)

theorem actual_to_possible (w : W) :
    (∀ D, Here D w → Possible R D w) ↔ R w w := by
  constructor
  · intro h
    obtain ⟨v,edge,⟨⟨same⟩⟩⟩ := h (singletonAt w) ⟨⟨rfl⟩⟩
    exact same.symm ▸ edge
  · exact fun edge _ actual => ⟨w,edge,actual⟩

theorem possible_to_actual (w : W) :
    (∀ D, Possible R D w → Here D w) ↔ ∀ v, R w v → v = w := by
  constructor
  · intro h v edge
    obtain ⟨⟨same⟩⟩ := h (singletonAt v) ⟨v,edge,⟨⟨rfl⟩⟩⟩
    exact same
  · rintro h D ⟨v,edge,hv⟩
    exact h v edge ▸ hv

theorem necessary_to_possible (w : W) :
    (∀ D, Necessary R D w → Possible R D w) ↔ ∃ v, R w v := by
  constructor
  · intro h
    obtain ⟨v,edge,_⟩ := h (fun _ => Unit) (fun _ _ => ⟨()⟩)
    exact ⟨v,edge⟩
  · rintro ⟨v,edge⟩ D h
    exact ⟨v,edge,h v edge⟩

theorem dead_end (w : W) (dead : ∀ v, ¬ R w v) (D : W → Type) :
    Necessary R D w ∧ ¬ Possible R D w :=
  ⟨fun v edge => (dead v edge).elim, fun ⟨v,edge,_⟩ => dead v edge⟩

/-- Keep the current empty domain and all arrows fixed. Only the
    interpretation at a distinct reachable world changes. -/
theorem hidden_alternative (w v : W) (edge : R w v) (distinct : v ≠ w) :
    ∃ A B, ¬ Here A w ∧ ¬ Here B w ∧ ¬ Possible R A w ∧ Possible R B w := by
  refine ⟨fun _ => Empty, singletonAt v, (empty_everywhere R w).1, ?_,
    (empty_everywhere R w).2, v, edge, ⟨⟨rfl⟩⟩⟩
  rintro ⟨⟨same⟩⟩
  exact distinct same

end ExistenceModal
