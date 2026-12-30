import Std

/-!
# When can a theory force two objects?

One sort, total operations, and freely interpreted relation symbols. Each
symbol has its own type of argument positions. This includes constants
(no positions) and permits infinite arities. Equality means Lean equality
of denotations. Distinct names need not have distinct denotations.

The first language has no falsity constant, negation, or relation with a
prescribed interpretation. It includes equations and definite Horn clauses.
The second example adds negation and explicitly states the law using it.
All conclusions concern models of these premises.
-/
namespace DistinctionModels

universe u v w d

def HasPair (A : Type d) : Prop := ∃ x y : A, x ≠ y

theorem no_pair_of_subsingleton (A : Type d) [Subsingleton A] : ¬ HasPair A := by
  rintro ⟨x, y, ne⟩
  exact ne (Subsingleton.elim x y)

structure Signature where
  Op : Type u
  arg : Op → Type v
  Rel : Type u
  slot : Rel → Type v

inductive Term (S : Signature) (V : Type w) where
  | var (x : V)
  | app (o : S.Op) (ts : S.arg o → Term S V)

-- Under a binder, none names the new variable and some x refers to x outside.
inductive Formula (S : Signature.{u,v}) : Type w → Type (max u v (w+1)) where
  | top {V} : Formula S V
  | eq {V} (s t : Term S V) : Formula S V
  | rel {V} (r : S.Rel) (ts : S.slot r → Term S V) : Formula S V
  | conj {V} (p q : Formula S V) : Formula S V
  | alt {V} (p q : Formula S V) : Formula S V
  | imp {V} (p q : Formula S V) : Formula S V
  | all {V} (p : Formula S (Option V)) : Formula S V
  | ex {V} (p : Formula S (Option V)) : Formula S V

structure Interpretation (S : Signature) (A : Type d) where
  op : ∀ o, (S.arg o → A) → A
  rel : ∀ r, (S.slot r → A) → Prop

section Theories

variable {S : Signature} {V : Type w} {A : Type d}

def eval (I : Interpretation S A) (ρ : V → A) : Term S V → A
  | .var x => ρ x
  | .app o ts => I.op o (fun i => eval I ρ (ts i))

def Holds (I : Interpretation S A) {V : Type w} (ρ : V → A) : Formula S V → Prop
  | .top => True
  | .eq s t => eval I ρ s = eval I ρ t
  | .rel r ts => I.rel r (fun i => eval I ρ (ts i))
  | .conj p q => Holds I ρ p ∧ Holds I ρ q
  | .alt p q => Holds I ρ p ∨ Holds I ρ q
  | .imp p q => Holds I ρ p → Holds I ρ q
  | .all p => ∀ x : A, Holds I (fun i => i.elim x ρ) p
  | .ex p => ∃ x : A, Holds I (fun i => i.elim x ρ) p

-- An arbitrary collection of axioms. Free variables are universally quantified.
def Models (I : Interpretation S A) (T : Formula S V → Prop) : Prop :=
  ∀ p, T p → ∀ ρ, Holds I ρ p

def collapse (S : Signature) : Interpretation S PUnit.{d+1} where
  op _ _ := .unit
  rel _ _ := True

theorem singleton_holds (p : Formula S V) (ρ : V → PUnit.{d+1}) :
    Holds (collapse S) ρ p := by
  induction p with
  | top => exact True.intro
  | eq => exact Subsingleton.elim _ _
  | rel => exact True.intro
  | conj _ _ hp hq => exact ⟨hp ρ, hq ρ⟩
  | alt _ _ hp _ => exact Or.inl (hp ρ)
  | imp _ _ _ hq => exact fun _ => hq ρ
  | all _ hp => exact fun _ => hp _
  | ex _ hp => exact ⟨.unit, hp _⟩

theorem singleton_model (T : Formula S V → Prop) :
    Models (collapse S : Interpretation S PUnit.{d+1}) T :=
  fun p _ ρ => singleton_holds p ρ

-- Even restricting semantic consequence to inhabited carriers leaves this model.
theorem cannot_force_pair (T : Formula S V → Prop) :
    ¬ ∀ (A : Type d) (I : Interpretation S A), Nonempty A → Models I T → HasPair A :=
  fun force => no_pair_of_subsingleton _ (force _ (collapse S) ⟨.unit⟩ (singleton_model T))

def ModelsEquations (I : Interpretation S A) (E : Term S V → Term S V → Prop) : Prop :=
  ∀ s t, E s t → ∀ ρ, eval I ρ s = eval I ρ t

theorem singleton_equational_model (E : Term S V → Term S V → Prop) :
    ModelsEquations (collapse S : Interpretation S PUnit.{d+1}) E :=
  fun s t _ ρ => singleton_holds (.eq s t) ρ

theorem equations_cannot_force_pair (E : Term S V → Term S V → Prop) :
    ¬ ∀ (A : Type d) (I : Interpretation S A), Nonempty A → ModelsEquations I E → HasPair A :=
  fun force => no_pair_of_subsingleton _
    (force _ (collapse S) ⟨.unit⟩ (singleton_equational_model E))

end Theories

section Reversal

variable {A : Type d}

-- No decision procedure for P, excluded middle or chosen truth value is needed.
theorem reversal_distinguishes {x y : A} {P : A → Prop} (flip : P y ↔ ¬ P x) :
    x ≠ y := by
  rintro rfl
  have no : ¬ P x := fun yes => flip.mp yes yes
  exact no (flip.mpr no)

/-- Quantifying over *all* predicates hides an exact equivalence. In the
reverse direction equality with y supplies the separating predicate. This
need not be an observation available in a restricted language. -/
theorem reversal_iff_distinct (x y : A) :
    (∃ P : A → Prop, P y ↔ ¬ P x) ↔ x ≠ y := by
  constructor
  · rintro ⟨_, flip⟩
    exact reversal_distinguishes flip
  · intro ne
    exact ⟨fun z => z = y, fun _ => ne, fun _ => rfl⟩

-- A *single* predicate reverses everywhere. Neither law mentions equality.
def Excludes (f : A → A) (P : A → Prop) : Prop := ∀ x, P (f x) → ¬ P x
def Responds (f : A → A) (P : A → Prop) : Prop := ∀ x, ¬ P x → P (f x)

theorem reversal_forces_pair {f : A → A} {P : A → Prop} (inhabited : Nonempty A)
    (excludes : Excludes f P) (responds : Responds f P) : HasPair A := by
  obtain ⟨x⟩ := inhabited
  exact ⟨x, f x, reversal_distinguishes (P := P) ⟨excludes x, responds x⟩⟩

-- An involution by itself allows both examples. Each also retains the
-- involution equation when we change just one of the three premises above.
def Twice (f : A → A) : Prop := ∀ x, f (f x) = x

theorem involution_allows_both :
    (Twice (id : Unit → Unit) ∧ ¬ HasPair Unit) ∧ (Twice Bool.not ∧ HasPair Bool) :=
  ⟨⟨fun _ => rfl, no_pair_of_subsingleton _⟩,
   ⟨by intro x; cases x <;> rfl, false, true, by decide⟩⟩

theorem reversal_model :
    Nonempty Bool ∧ Twice Bool.not ∧
      Excludes Bool.not (fun b => b = true) ∧ Responds Bool.not (fun b => b = true) := by
  refine ⟨⟨false⟩, involution_allows_both.2.1, ?_, ?_⟩
  · intro x
    cases x <;> decide
  · intro x
    cases x <;> decide

theorem without_exclusion :
    ∃ (f : Unit → Unit) (P : Unit → Prop),
      Nonempty Unit ∧ Twice f ∧ Responds f P ∧ ¬ Excludes f P ∧ ¬ HasPair Unit :=
  ⟨id, fun _ => True, ⟨()⟩, fun _ => rfl, fun _ _ => True.intro,
   fun h => h () True.intro True.intro, no_pair_of_subsingleton _⟩

theorem without_response :
    ∃ (f : Unit → Unit) (P : Unit → Prop),
      Nonempty Unit ∧ Twice f ∧ Excludes f P ∧ ¬ Responds f P ∧ ¬ HasPair Unit :=
  ⟨id, fun _ => False, ⟨()⟩, fun _ => rfl, fun _ h => False.elim h,
   fun h => h () id, no_pair_of_subsingleton _⟩

theorem without_inhabitant :
    ∃ (f : Empty → Empty) (P : Empty → Prop),
      ¬ Nonempty Empty ∧ Twice f ∧ Excludes f P ∧ Responds f P ∧ ¬ HasPair Empty :=
  ⟨id, fun _ => False, fun ⟨x⟩ => Empty.elim x, fun _ => rfl,
   fun x => Empty.elim x, fun x => Empty.elim x, no_pair_of_subsingleton _⟩

end Reversal

end DistinctionModels
