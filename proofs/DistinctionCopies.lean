import Std

/- Complete theories can miss duplicates. Relation symbols may have
   different arities. Variables under a binder use none for the bound
   variable. There is no equality atom or other test for identity. -/
namespace DistinctionCopies

inductive Query {S : Type} (I : S → Type) : Type → Type 1 where
  | atom {V} (s : S) (args : I s → V) : Query I V
  | bot {V} : Query I V
  | conj {V} (p q : Query I V) : Query I V
  | alt {V} (p q : Query I V) : Query I V
  | imp {V} (p q : Query I V) : Query I V
  | all {V} (p : Query I (Option V)) : Query I V
  | ex {V} (p : Query I (Option V)) : Query I V

variable {S X Y V : Type} {I : S → Type}
abbrev Relations {S : Type} (I : S → Type) (X : Type) :=
  ∀ s, (I s → X) → Prop

def bind (v : V → X) (x : X) : Option V → X
  | none => x
  | some i => v i

def holds (r : Relations I X) {V : Type} (v : V → X) : Query I V → Prop
  | .atom s t => r s (fun i => v (t i))
  | .bot => False
  | .conj p q => holds r v p ∧ holds r v q
  | .alt p q => holds r v p ∨ holds r v q
  | .imp p q => holds r v p → holds r v q
  | .all p => ∀ x, holds r (bind v x) p
  | .ex p => ∃ x, holds r (bind v x) p

def pull (f : Y → X) (r : Relations I X) : Relations I Y :=
  fun s t => r s (fun i => f (t i))

private theorem extend {f : Y → X} {v : V → Y} {w : V → X}
    (matchVal : ∀ i, f (v i) = w i) (y : Y) :
    ∀ i, f (bind v y i) = bind w (f y) i := by
  rintro (_|i)
  · rfl
  · exact matchVal i

theorem preserve (f : Y → X) (onto : ∀ x, ∃ y, f y = x) (r : Relations I X)
    (p : Query I V) (v : V → Y) (w : V → X) (matchVal : ∀ i, f (v i) = w i) :
    holds (pull f r) v p ↔ holds r w p := by
  induction p with
  | atom s t =>
    have eq : (fun i => f (v (t i))) = (fun i => w (t i)) :=
      funext (fun i => matchVal (t i))
    exact Iff.of_eq (congrArg (r s) eq)
  | bot => exact Iff.rfl
  | conj _ _ ih jh => exact and_congr (ih v w matchVal) (jh v w matchVal)
  | alt _ _ ih jh => exact or_congr (ih v w matchVal) (jh v w matchVal)
  | imp _ _ ih jh =>
    have a := ih v w matchVal
    have b := jh v w matchVal
    exact ⟨fun h x => b.mp (h (a.mpr x)), fun h x => b.mpr (h (a.mp x))⟩
  | all _ ih =>
    constructor
    · intro h x
      obtain ⟨y, rfl⟩ := onto x
      exact (ih _ _ (extend matchVal y)).mp (h y)
    · exact fun h y => (ih _ _ (extend matchVal y)).mpr (h (f y))
  | ex _ ih =>
    constructor
    · rintro ⟨y,h⟩
      exact ⟨f y, (ih _ _ (extend matchVal y)).mp h⟩
    · rintro ⟨x,h⟩
      obtain ⟨y, rfl⟩ := onto x
      exact ⟨y, (ih _ _ (extend matchVal y)).mpr h⟩

def answer (r : Relations I X) (p : Query I Empty) := holds r Empty.elim p

theorem same_sentences (f : Y → X) (onto : ∀ x, ∃ y, f y = x)
    (r : Relations I X) (p : Query I Empty) :
    answer (pull f r) p ↔ answer r p :=
  preserve f onto r p _ _ (fun i => nomatch i)

/-- No restriction on how many sentences the verdict uses. Respect
    of pointwise logical equivalence is an explicit premise. -/
theorem cannot_count (r : Relations I Unit)
    (verdict : (Query I Empty → Prop) → Prop)
    (respects : ∀ a b, (∀ p, a p ↔ b p) → (verdict a ↔ verdict b)) :
    ¬ ∀ (X : Type) (_ : X) (s : Relations I X),
      verdict (answer s) ↔ ∃ x y : X, x ≠ y := by
  intro exactOn
  let f : Bool → Unit := fun _ => ()
  have same := respects _ _ (same_sentences f (fun _ => ⟨false,rfl⟩) r)
  have pair := (exactOn Bool true (pull f r)).mpr ⟨false,true,Bool.false_ne_true⟩
  obtain ⟨x,y,ne⟩ := (exactOn Unit () r).mp (same.mp pair)
  exact ne (Subsingleton.elim x y)

/-- An equality test changes the language. Its negation can separate
    the very same two models. -/
theorem equality_control :
    (∃ x y : Bool, x ≠ y) ∧ ¬ (∃ x y : Unit, x ≠ y) := by
  refine ⟨⟨false,true,Bool.false_ne_true⟩, ?_⟩
  rintro ⟨x,y,ne⟩
  exact ne (Subsingleton.elim x y)

end DistinctionCopies
