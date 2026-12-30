import Std

/- An arithmetic example. The object structures may vary. The surrounding
   Lean language, its Nat and its induction principle are explicit premises
   of this metatheory. No claim of obtaining them from empty assumptions. -/
namespace ArithmeticBoundary

variable {S : Type}

structure Frame (S : Type) where
  zero : S
  next : S → S
  plus : S → S → S

structure Laws (F : Frame S) : Prop where
  fresh : ∀ x, F.next x ≠ F.zero
  cancel : ∀ x y, F.next x = F.next y → x = y
  predecessor : ∀ x, x ≠ F.zero → ∃ y, F.next y = x
  base : ∀ x, F.plus x F.zero = x
  step : ∀ x y, F.plus x (F.next y) = F.next (F.plus x y)

def numeral (F : Frame S) : Nat → S
  | 0 => F.zero
  | n+1 => F.next (numeral F n)

-- A full predicate quantifier at the meta level. This is stronger
-- than quantifying only over formulas of a first-order language.
def Induction (F : Frame S) :=
  ∀ P : S → Prop, P F.zero → (∀ x, P x → P (F.next x)) → ∀ x, P x

theorem induction_iff_generated (F : Frame S) :
    Induction F ↔ ∀ x, ∃ n, numeral F n = x := by
  constructor
  · intro h
    apply h (fun x => ∃ n, numeral F n = x)
    · exact ⟨0,rfl⟩
    · rintro x ⟨n,rfl⟩
      exact ⟨n+1,rfl⟩
  · intro gen P init step x
    obtain ⟨n,rfl⟩ := gen x
    induction n with
    | zero => exact init
    | succ n ih => exact step _ ih

theorem distinct {F : Frame S} (h : Laws F) (n m : Nat)
    (eq : numeral F n = numeral F m) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact False.elim (h.fresh _ eq.symm)
  | succ n ih =>
    cases m with
    | zero => exact False.elim (h.fresh _ eq)
    | succ m => exact congrArg Nat.succ (ih m (h.cancel _ _ eq))

theorem preserves_addition {F : Frame S} (h : Laws F) (n m : Nat) :
    F.plus (numeral F n) (numeral F m) = numeral F (n+m) := by
  induction m with
  | zero => exact h.base _
  | succ m ih =>
    rw [numeral, h.step, ih]
    rfl

-- Universal instances on numerals are identical for all the frames.
-- Full induction additionally excludes elements beyond those numerals.
theorem unique_numeral {F : Frame S} (h : Laws F) (ind : Induction F) (x : S) :
    ∃ n, numeral F n = x ∧ ∀ m, numeral F m = x → m = n := by
  obtain ⟨n,eq⟩ := (induction_iff_generated F).mp ind x
  exact ⟨n,eq,fun m e => distinct h m n (e.trans eq.symm)⟩

def ordinary : Frame Nat := ⟨0,Nat.succ,Nat.add⟩

theorem ordinary_laws : Laws ordinary where
  fresh := Nat.succ_ne_zero
  cancel := fun _ _ => Nat.succ.inj
  predecessor := by
    intro x h
    cases x with
    | zero => exact False.elim (h rfl)
    | succ x => exact ⟨x,rfl⟩
  base := fun _ => rfl
  step := fun _ _ => rfl

theorem ordinary_induction : Induction ordinary := by
  intro P z s n
  exact Nat.rec z s n

-- none is an extra point, fixed by successor and absorbing for addition.
def larger : Frame (Option Nat) where
  zero := some 0
  next := Option.map Nat.succ
  plus := fun x y => match x,y with
    | some a, some b => some (a+b)
    | _, _ => none

theorem larger_laws : Laws larger where
  fresh := by intro x; cases x <;> simp [larger]
  cancel := by intro x y; cases x <;> cases y <;> simp [larger]
  predecessor := by
    intro x h
    cases x with
    | none => exact ⟨none,rfl⟩
    | some n =>
      cases n with
      | zero => exact False.elim (h rfl)
      | succ n => exact ⟨some n,rfl⟩
  base := by intro x; cases x <;> rfl
  step := by intro x y; cases x <;> cases y <;> rfl

theorem finite_experiments (n : Nat) : numeral larger n = some n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral, ih]; rfl

theorem larger_fails_induction : ¬ Induction larger := by
  intro h
  obtain ⟨n,e⟩ := (induction_iff_generated larger).mp h none
  rw [finite_experiments] at e
  contradiction

-- Every closed term made from zero, successor and addition has the
-- same observable value, including arbitrarily deeply nested terms.
inductive Term where
  | zero
  | next (x : Term)
  | plus (x y : Term)

def eval (F : Frame S) : Term → S
  | .zero => F.zero
  | .next x => F.next (eval F x)
  | .plus x y => F.plus (eval F x) (eval F y)

theorem agree_on_terms (t : Term) : eval larger t = some (eval ordinary t) := by
  induction t with
  | zero => rfl
  | next x ih => rw [eval,ih]; rfl
  | plus x y ih jh => rw [eval, ih, jh]; rfl

theorem same_equations (t u : Term) :
    eval larger t = eval larger u ↔ eval ordinary t = eval ordinary u := by
  rw [agree_on_terms, agree_on_terms, Option.some.injEq]

theorem separating_sentence :
    (∃ x, larger.next x = x) ∧ ¬ (∃ n, ordinary.next n = n) := by
  refine ⟨⟨none,rfl⟩, ?_⟩
  rintro ⟨n,h⟩
  exact Nat.succ_ne_self n h

-- A disjoint integer chain also satisfies the five laws. It has no
-- fixed point of successor, so excluding fixed points alone cannot
-- replace induction. Addition agrees with ordinary addition on numerals.
def chain : Frame (Sum Nat Int) where
  zero := .inl 0
  next x := match x with
    | .inl n => .inl (n+1)
    | .inr z => .inr (z+1)
  plus x y := match x,y with
    | .inl n, .inl m => .inl (n+m)
    | .inl n, .inr z => .inr (n+z)
    | .inr z, .inl n => .inr (z+n)
    | .inr z, .inr w => .inr (z+w)

theorem chain_laws : Laws chain where
  fresh := by intro x; cases x <;> simp [chain]
  cancel := by intro x y; cases x <;> cases y <;> simp [chain]
  predecessor := by
    intro x h
    cases x with
    | inl n =>
      cases n with
      | zero => exact False.elim (h rfl)
      | succ n => exact ⟨.inl n,rfl⟩
    | inr z => exact ⟨.inr (z-1),by simp [chain]⟩
  base := by intro x; cases x <;> simp [chain]
  step := by intro x y; cases x <;> cases y <;> simp [chain] <;> omega

theorem chain_terms (t : Term) : eval chain t = .inl (eval ordinary t) := by
  induction t with
  | zero => rfl
  | next x ih => rw [eval,ih]; rfl
  | plus x y ih jh => rw [eval, ih, jh]; rfl

theorem chain_no_fixed_point (x : Sum Nat Int) : chain.next x ≠ x := by
  cases x <;> simp [chain] <;> omega

theorem chain_fails_induction : ¬ Induction chain := by
  intro ind
  let P : Sum Nat Int → Prop := fun x => ∃ n, x = .inl n
  have bad := ind P ⟨0,rfl⟩ (by rintro _ ⟨n,rfl⟩; exact ⟨n+1,rfl⟩) (.inr 0)
  obtain ⟨_,h⟩ := bad
  contradiction

-- The second distinguishing equation found by the affine search.
theorem chain_separator :
    (∃ x, x = chain.next (chain.plus x x)) ∧
    ¬ (∃ y, y = ordinary.next (ordinary.plus y y)) := by
  refine ⟨⟨.inr (-1),by decide⟩, ?_⟩
  rintro ⟨y,h⟩
  change y = y+y+1 at h
  omega

end ArithmeticBoundary
