import Std

/- Logical comparison with an unrestricted set of propositional variables.
   Only negation and disjunction are in the syntax. No truth constants or
   built-in implication. LP designates both yes and both. -/
namespace MatrixLogic

inductive Formula (V : Type) where
  | var (v : V)
  | neg (x : Formula V)
  | disj (x y : Formula V)

variable {V : Type}

inductive Value where
  | no
  | both
  | yes
  deriving DecidableEq

open Value

def flip : Value → Value
  | no => yes
  | both => both
  | yes => no

def join : Value → Value → Value
  | no, x => x
  | yes, _ => yes
  | both, yes => yes
  | both, _ => both

def classicalEval (v : V → Bool) : Formula V → Bool
  | .var i => v i
  | .neg x => !(classicalEval v x)
  | .disj x y => classicalEval v x || classicalEval v y

def lpEval (v : V → Value) : Formula V → Value
  | .var i => v i
  | .neg x => flip (lpEval v x)
  | .disj x y => join (lpEval v x) (lpEval v y)

def embed (b : Bool) : Value := if b then yes else no
def resolve : Value → Bool
  | no => false
  | _ => true

theorem embedded (v : V → Bool) (x : Formula V) :
    lpEval (embed ∘ v) x = embed (classicalEval v x) := by
  induction x with
  | var => rfl
  | neg x ih =>
    rw [lpEval, classicalEval, ih]
    cases classicalEval v x <;> rfl
  | disj x y ih jh =>
    rw [lpEval, classicalEval, ih, jh]
    cases classicalEval v x <;> cases classicalEval v y <;> rfl

def Compatible (z : Value) (b : Bool) := z = both ∨ z = embed b

theorem flip_respects (z : Value) (a : Bool) :
    Compatible z a → Compatible (flip z) (!a) := by
  unfold Compatible
  cases z <;> cases a <;> decide

theorem join_respects (x y : Value) (a b : Bool) :
    Compatible x a → Compatible y b → Compatible (join x y) (a || b) := by
  unfold Compatible
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem resolution (v : V → Value) (f : Formula V) :
    Compatible (lpEval v f) (classicalEval (resolve ∘ v) f) := by
  induction f with
  | var i =>
    change Compatible (v i) (resolve (v i))
    unfold Compatible
    cases v i <;> decide
  | neg x ih => exact flip_respects _ _ ih
  | disj x y ih jh => exact join_respects _ _ _ _ ih jh

theorem designated_embed (b : Bool) : embed b ≠ no ↔ b = true := by
  cases b <;> decide

theorem same_theorems (f : Formula V) :
    (∀ v, classicalEval v f = true) ↔ (∀ w, lpEval w f ≠ no) := by
  constructor
  · intro classical w
    have h := resolution w f
    rw [classical] at h
    rcases h with h | h <;> rw [h] <;> decide
  · intro paraconsistent v
    apply (designated_embed _).mp
    rw [← embedded]
    exact paraconsistent _

theorem lp_transfers (X : Formula V → Prop) (f : Formula V)
    (valid : ∀ w, (∀ g, X g → lpEval w g ≠ no) → lpEval w f ≠ no) :
    ∀ v, (∀ g, X g → classicalEval v g = true) → classicalEval v f = true := by
  intro v h
  apply (designated_embed _).mp
  rw [← embedded]
  apply valid
  intro g hg
  rw [embedded, designated_embed]
  exact h g hg

theorem explosion_separates :
    (∀ v : Bool → Bool, v true = true → (!v true) = true → v false = true) ∧
    (∃ v : Bool → Value, v true ≠ no ∧ flip (v true) ≠ no ∧ v false = no) := by
  constructor
  · intro v h k
    simp [h] at k
  · exact ⟨fun b => if b then both else no, by decide, by decide, rfl⟩

-- The table search uses semantic pairs. Closure under term formation
-- is sufficient even though the formulas have no size bound.
structure Algebra (S : Type) where
  u : S → S
  b : S → S → S

def interp {S : Type} (a : Algebra S) (v : V → S) : Formula V → S
  | .var x => v x
  | .neg x => a.u (interp a v x)
  | .disj x y => a.b (interp a v x) (interp a v y)

theorem saturation {S T : Type} (a : Algebra S) (b : Algebra T)
    (u : V → S) (v : V → T) (present : S → T → Prop)
    (vars : ∀ x, present (u x) (v x))
    (unary : ∀ x y, present x y → present (a.u x) (b.u y))
    (binary : ∀ x y z w, present x y → present z w → present (a.b x z) (b.b y w))
    (f : Formula V) : present (interp a u f) (interp b v f) := by
  induction f with
  | var x => exact vars x
  | neg _ ih => exact unary _ _ ih
  | disj _ _ ih jh => exact binary _ _ _ _ ih jh

end MatrixLogic
