import Std

/- Is the recorded vocabulary adequate? The first theorem checks a
   projection of a panel. The second concerns invisible extensions even
   after every configuration in the original panel has been tested. -/
namespace TrustBoundary

universe u
variable {α : Type u}

abbrev Setting (α : Type u) := α → Prop

def Sub (s t : Setting α) := ∀ i, s i → t i
def Mono (P : Setting α → Prop) := ∀ s t, Sub s t → P s → P t
def view (v s : Setting α) : Setting α := fun i => v i ∧ s i

def Explains (v : Setting α) (yes no : Setting α → Prop) (P : Setting α → Prop) : Prop :=
  (∀ s, yes s → P (view v s)) ∧ (∀ t, no t → ¬ P (view v t))

/-- Every positive must have a visible feature missing from each
    negative, in the finite decidable case. State this without choice
    as the impossibility of one projected row including the other. -/
theorem projection (v : Setting α) (yes no : Setting α → Prop) :
    (∃ P, Mono P ∧ Explains v yes no P) ↔
    ∀ s, yes s → ∀ t, no t → ¬ Sub (view v s) (view v t) := by
  constructor
  · rintro ⟨P, mono, pos, neg⟩ s hs t ht le
    exact neg t ht (mono _ _ le (pos s hs))
  · intro sep
    refine ⟨fun x => ∃ s, yes s ∧ Sub (view v s) x, ?_, ?_, ?_⟩
    · rintro x y le ⟨s, hs, sub⟩
      exact ⟨s, hs, fun i hi => le i (sub i hi)⟩
    · exact fun s hs => ⟨s, hs, fun _ h => h⟩
    · rintro t ht ⟨s, hs, sub⟩
      exact sep s hs t ht sub

def liftSetting (s : Setting α) (d : Prop) : Setting (Option α)
  | some i => s i
  | none => d

def depends (Q : Setting (Option α) → Prop) :=
  ∃ s, Q (liftSetting s True) ∧ ¬ Q (liftSetting s False)

/-- All old tests silently run with the new assumption enabled.
    The rival requiring that bit remains monotone. There must be at
    least one old success for its loss to be observable. -/
theorem invisible_dependency (P : Setting α → Prop) (mono : Mono P)
    (ok : ∃ s, P s) :
    ∃ Q R : Setting (Option α) → Prop, Mono Q ∧ Mono R ∧
      (∀ s, (Q (liftSetting s True) ↔ P s) ∧ (R (liftSetting s True) ↔ P s)) ∧
      ¬ depends Q ∧ depends R := by
  let Q : Setting (Option α) → Prop := fun x => P (fun i => x (some i))
  let R : Setting (Option α) → Prop := fun x => Q x ∧ x none
  have mq : Mono Q := fun _ _ le => mono _ _ (fun i => le (some i))
  refine ⟨Q, R, mq, ?_, ?_, ?_, ?_⟩
  · exact fun x y le hx => ⟨mq x y le hx.1, le none hx.2⟩
  · exact fun _ => ⟨Iff.rfl, ⟨fun h => h.1, fun h => ⟨h, True.intro⟩⟩⟩
  · rintro ⟨s, good, bad⟩
    exact bad good
  · obtain ⟨s, h⟩ := ok
    exact ⟨s, ⟨h, True.intro⟩, fun h => h.2⟩

/-- No choice of test of the full old acceptance table can correctly
    decide dependence across all monotone extensions. -/
theorem no_detector (P : Setting α → Prop) (mono : Mono P) (ok : ∃ s, P s)
    (answer : Prop) :
    ¬ ∀ Q : Setting (Option α) → Prop, Mono Q →
      (∀ s, Q (liftSetting s True) ↔ P s) → (answer ↔ depends Q) := by
  obtain ⟨Q,R,mq,mr,h,no,yes⟩ := invisible_dependency P mono ok
  intro cert
  exact no ((cert Q mq (fun s => (h s).1)).mp ((cert R mr (fun s => (h s).2)).mpr yes))

end TrustBoundary
