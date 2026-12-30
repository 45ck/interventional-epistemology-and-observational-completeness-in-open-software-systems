import Std

/-!
A node stands for a family of claims indexed by a natural number. Each edge
points from a conclusion to a possible premise. The index cannot increase.
An edge marked true requires strict decrease. A second, static height must
decrease on every unmarked edge. These are sufficient conditions for induction
on instances even when the graph of node names contains cycles.

The finite converse concerns a uniform guarantee over all interpretations
in this single-index model. A particular true claim can have a useless cycle.
-/
namespace JustificationDescent

universe u
variable {V : Type u}
abbrev Edge (V : Type u) := V → V → Bool → Prop

def Premise (E : Edge V) (i : V) (n : Nat) (j : V) (m : Nat) :=
  ∃ strict, E i j strict ∧ m ≤ n ∧ (strict = true → m < n)

def Ranked (E : Edge V) (height : V → Nat) :=
  ∀ i j, E i j false → height j < height i

def Local (E : Edge V) (claim : V → Nat → Prop) :=
  ∀ i n, (∀ j m, Premise E i n j m → claim j m) → claim i n

def Propagates (E : Edge V) (bad : V → Nat → Prop) :=
  ∀ i n, bad i n → ∃ j m, Premise E i n j m ∧ bad j m

variable {E : Edge V} {height : V → Nat} {claim bad : V → Nat → Prop}

/-- The local obligation includes a proof at every premise-free instance. -/
theorem leaf (step : Local E claim) (i : V) (n : Nat)
    (none : ∀ j m, ¬ Premise E i n j m) : claim i n :=
  step i n (fun j m edge => (none j m edge).elim)

theorem zero_leaf (step : Local E claim) (i : V)
    (onlyStrict : ∀ j, ¬ E i j false) : claim i 0 := by
  apply leaf step
  rintro j m ⟨b, e, _, decrease⟩
  cases b with
  | false => exact onlyStrict j e
  | true => exact Nat.not_lt_zero m (decrease rfl)

/-- Lexicographic induction on the changing index and the static height.
    A strict step may reset the height to any natural number. -/
theorem sound (rank : Ranked E height) (step : Local E claim) :
    ∀ i n, claim i n := by
  intro i n
  refine Nat.strongRecOn (motive := fun k => ∀ v, claim v k) n ?_ i
  intro k earlier v
  refine Nat.strongRecOn (motive := fun h => ∀ w, height w = h → claim w k)
    (height v) ?_ v rfl
  intro h lower w eq
  apply step
  rintro j m ⟨b, e, le, decrease⟩
  cases b with
  | true => exact earlier m (decrease rfl) j
  | false =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact earlier m lt j
    · exact lower (height j) (eq ▸ rank w j e) j rfl

theorem local_neg_of_propagates (step : Propagates E bad) :
    Local E (fun i n => ¬ bad i n) := by
  intro i n prev fails
  obtain ⟨j, m, edge, next⟩ := step i n fails
  exact prev j m edge next

/-- Each failure need only pass to one eligible premise. No global choice
    of a path and no decision procedure for failures is needed. -/
theorem no_failure (rank : Ranked E height) (step : Propagates E bad) :
    ∀ i n, ¬ bad i n :=
  sound rank (local_neg_of_propagates step)

/-- With failure defined as negation, the preceding result gives double
    negation. Decidability suffices for the last step to a positive claim. -/
theorem sound_of_failure [∀ i n, Decidable (claim i n)]
    (rank : Ranked E height) (step : Propagates E (fun i n => ¬ claim i n)) :
    ∀ i n, claim i n :=
  fun i n => Decidable.byContradiction (no_failure rank step i n)

/-- Positive-length walks along unmarked edges only. -/
inductive Walk (E : Edge V) : V → V → Prop where
  | one {i j} : E i j false → Walk E i j
  | cons {i j k} : E i j false → Walk E j k → Walk E i k

def Progress (E : Edge V) := ∀ i, ¬ Walk E i i

theorem walk_decreases (rank : Ranked E height) {i j : V} (path : Walk E i j) :
    height j < height i := by
  induction path with
  | one e => exact rank _ _ e
  | cons e _ ih => exact Nat.lt_trans ih (rank _ _ e)

theorem progress_of_ranked (rank : Ranked E height) : Progress E :=
  fun _ loop => Nat.lt_irrefl _ (walk_decreases rank loop)

def Uniform (E : Edge V) :=
  ∀ bad, Propagates E bad → ∀ i n, ¬ bad i n

/-- An unmarked loop supports a spurious failure at any fixed index.
    Use every node with an unmarked walk back to the loop's start. -/
theorem progress_of_uniform (safe : Uniform E) : Progress E := by
  intro root loop
  let fails := fun (i : V) (_ : Nat) => Walk E i root
  have step : Propagates E fails := by
    intro i n path
    cases path with
    | one e => exact ⟨_, n, ⟨false, e, Nat.le_refl _, nofun⟩, loop⟩
    | cons e tail => exact ⟨_, n, ⟨false, e, Nat.le_refl _, nofun⟩, tail⟩
  exact safe fails step root 0 loop

/- Finite converse. Allow intermediate vertices from a list, one pivot
   at a time. The base case always requires an actual edge, including
   when source and target coincide. -/
private def Via (E : Edge V) : List V → V → V → Prop
  | [], i, j => E i j false
  | x :: xs, i, j => Via E xs i j ∨ (Via E xs i x ∧ Via E xs x j)

private theorem via_edge {i j : V} (e : E i j false) (xs : List V) : Via E xs i j := by
  induction xs with
  | nil => exact e
  | cons _ _ ih => exact Or.inl ih

private theorem via_join {xs : List V} {i j k : V} (mem : j ∈ xs)
    (a : Via E xs i j) (b : Via E xs j k) : Via E xs i k := by
  induction xs generalizing i k with
  | nil => cases mem
  | cons x xs ih =>
    rw [Via] at a b ⊢
    cases mem with
    | head => exact Or.inr ⟨a.elim id And.left, b.elim id And.right⟩
    | tail _ tail =>
      rcases a with a | ⟨a, c⟩ <;> rcases b with b | ⟨b, d⟩
      · exact Or.inl (ih tail a b)
      · exact Or.inr ⟨ih tail a b, d⟩
      · exact Or.inr ⟨a, ih tail c b⟩
      · exact Or.inr ⟨a, d⟩

private theorem walk_join {i j k : V} (a : Walk E i j) (b : Walk E j k) :
    Walk E i k := by
  induction a with
  | one e => exact .cons e b
  | cons e _ ih => exact .cons e (ih b)

private theorem via_walk {xs : List V} {i j : V} (path : Via E xs i j) :
    Walk E i j := by
  induction xs generalizing i j with
  | nil => exact .one path
  | cons _ _ ih =>
    rw [Via] at path
    exact path.elim ih (fun p => walk_join (ih p.1) (ih p.2))

/-- Count inclusions directly, retaining a witness of strict inclusion. -/
private theorem filter_order {p q : V → Bool} (xs : List V)
    (sub : ∀ t, p t = true → q t = true) :
    (xs.filter p).length ≤ (xs.filter q).length ∧
    (∀ j, j ∈ xs → q j = true → (p j ≠ true) →
      (xs.filter p).length < (xs.filter q).length) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _, fun _ mem => nomatch mem⟩
  | cons x xs ih =>
    by_cases a : p x = true
    · rw [List.filter_cons_of_pos a, List.filter_cons_of_pos (sub x a)]
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      intro j mem yes no
      cases mem with
      | head => exact (no a).elim
      | tail _ tail => exact Nat.succ_lt_succ (ih.2 j tail yes no)
    · rw [List.filter_cons_of_neg a]
      by_cases b : q x = true
      · rw [List.filter_cons_of_pos b]
        exact ⟨Nat.le_succ_of_le ih.1, fun _ _ _ _ => Nat.lt_succ_of_le ih.1⟩
      · rw [List.filter_cons_of_neg b]
        refine ⟨ih.1, ?_⟩
        intro j mem yes no
        cases mem with
        | head => exact (b yes).elim
        | tail _ tail => exact ih.2 j tail yes no

private theorem filter_all (xs : List V) : xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons_of_pos (p := fun _ : V => true) rfl, ih]

section Finite
variable [unmarked : ∀ i j, Decidable (E i j false)]

private def viaDec (E : Edge V) [base : ∀ i j, Decidable (E i j false)] :
    ∀ xs, DecidableRel (Via E xs)
  | [] => base
  | x :: xs => fun i j =>
    letI := viaDec E xs
    show Decidable (Via E xs i j ∨ (Via E xs i x ∧ Via E xs x j)) from inferInstance

/-- Count listed vertices reachable by a nonempty unmarked walk.
    Repetitions in the list are allowed. -/
def reachHeight (E : Edge V) [∀ i j, Decidable (E i j false)] (xs : List V) (i : V) :=
  (xs.filter fun j => @decide (Via E xs i j) (viaDec E xs i j)).length

include unmarked

theorem finite_rank_iff (xs : List V) (cover : ∀ i, i ∈ xs) :
    (∃ h, Ranked E h ∧ ∀ i, h i < xs.length) ↔ Progress E := by
  constructor
  · rintro ⟨_, rank, _⟩
    exact progress_of_ranked rank
  · intro progress
    letI := viaDec E xs
    refine ⟨reachHeight E xs, ?_, ?_⟩
    · intro i j e
      refine (filter_order xs ?_).2 j (cover j) ?_ ?_
      · exact fun _ yes => decide_eq_true (via_join (cover j) (via_edge e xs)
          (of_decide_eq_true yes))
      · exact decide_eq_true (via_edge e xs)
      · exact fun yes => progress j (via_walk (of_decide_eq_true yes))
    · intro i
      calc
        _ < (xs.filter (fun _ => true)).length :=
          (filter_order xs (fun _ _ => rfl)).2 i (cover i) rfl
            (fun yes => progress i (via_walk (of_decide_eq_true yes)))
        _ = xs.length := congrArg List.length (filter_all xs)

theorem finite_uniform_iff (xs : List V) (cover : ∀ i, i ∈ xs) :
    Uniform E ↔ Progress E := by
  refine ⟨progress_of_uniform, fun progress => ?_⟩
  obtain ⟨_, rank, _⟩ := (finite_rank_iff xs cover).mpr progress
  exact fun _ step => no_failure rank step

/-- The same exact criterion for direct local proof obligations. The
    quantifier over all claim families is essential to the converse. -/
theorem finite_sound_iff (xs : List V) (cover : ∀ i, i ∈ xs) :
    (∀ p, Local E p → ∀ i n, p i n) ↔ Progress E := by
  constructor
  · intro all
    exact progress_of_uniform (fun _ step => all _ (local_neg_of_propagates step))
  · intro progress
    obtain ⟨_, rank, _⟩ := (finite_rank_iff xs cover).mpr progress
    exact fun _ step => sound rank step

end Finite

/- Without a finite cover, a one-way infinite chain can fail the uniform
   test without containing any loop. -/
def chain : Edge Nat := fun i j b => j = i + 1 ∧ b = false

theorem infinite_chain : Progress chain ∧ ¬ Uniform chain := by
  have rises {i j} (path : Walk chain i j) : i < j := by
    induction path with
    | one e => exact e.1.symm ▸ Nat.lt_succ_self _
    | cons e _ ih => exact Nat.lt_trans (e.1.symm ▸ Nat.lt_succ_self _) ih
  refine ⟨fun i loop => Nat.lt_irrefl i (rises loop), ?_⟩
  intro safe
  exact safe (fun _ _ => True)
    (fun i n _ => ⟨i+1, n, ⟨false, ⟨rfl, rfl⟩, Nat.le_refl _, nofun⟩, trivial⟩)
    0 0 trivial

namespace Four

/- The four names are roles in a finite example. The propositions below
   concern an explicit rotating pointer. The names give no philosophical
   implication from one concept to another. -/
inductive Role where
  | existence | distinction | logic | possibility
  deriving DecidableEq
open Role

def needs : Role → Role
  | existence => distinction
  | distinction => logic
  | logic => possibility
  | possibility => existence

def mark (guard : Bool) : Role → Bool
  | possibility => guard
  | _ => false

def cycle (guard : Bool) : Edge Role :=
  fun i j b => j = needs i ∧ b = mark guard i

def phase : Role → Nat
  | existence => 3
  | distinction => 2
  | logic => 1
  | possibility => 0

local instance unmarkedDec (i j : Role) : Decidable (cycle true i j false) :=
  inferInstanceAs (Decidable (j = needs i ∧ false = mark true i))

theorem computed_height (i : Role) :
    reachHeight (cycle true) [existence, distinction, logic, possibility] i = phase i := by
  cases i <;> decide

theorem ranked_cycle : Ranked (cycle true) phase := by
  rintro i _ ⟨rfl, label⟩
  cases i with
  | possibility => nomatch label
  | _ => decide

/-- The pointer starts at possibility. The direction of evaluation is
    opposite the direction in which a proof seeks its premises. -/
def advance : Role → Role
  | possibility => logic
  | logic => distinction
  | distinction => existence
  | existence => possibility

def pointer : Nat → Role
  | 0 => possibility
  | n+1 => advance (pointer n)

def AtStep (i : Role) (n : Nat) := pointer (4*n + phase i) = i

theorem pointer_local : Local (cycle true) AtStep := by
  intro i n prev
  cases i with
  | existence =>
    exact congrArg advance (prev distinction n ⟨false, ⟨rfl, rfl⟩, Nat.le_refl _, nofun⟩)
  | distinction =>
    exact congrArg advance (prev logic n ⟨false, ⟨rfl, rfl⟩, Nat.le_refl _, nofun⟩)
  | logic =>
    exact congrArg advance (prev possibility n ⟨false, ⟨rfl, rfl⟩, Nat.le_refl _, nofun⟩)
  | possibility =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg advance (prev existence n
        ⟨true, ⟨rfl, rfl⟩, Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩)

theorem pointer_correct (i : Role) (n : Nat) : pointer (4*n + phase i) = i :=
  sound ranked_cycle pointer_local i n

/-- A marked cycle still cannot license an unsupported false base. -/
theorem false_base_rejected : ¬ Local (cycle true) (fun _ _ => False) :=
  fun step => zero_leaf step possibility (fun _ h => Bool.false_ne_true h.2)

/-- Remove only the strict mark. Each false conclusion can now cite a
    false premise at the identical index, including at zero. -/
theorem unmarked_cycle :
    Local (cycle false) (fun _ _ => False) ∧
    Propagates (cycle false) (fun _ _ => True) ∧
    ¬ Progress (cycle false) := by
  have same (i : Role) (n : Nat) : Premise (cycle false) i n (needs i) n :=
    ⟨false, ⟨rfl, by cases i <;> rfl⟩, Nat.le_refl _, nofun⟩
  refine ⟨fun i n prev => prev _ _ (same i n),
    fun i n _ => ⟨_, _, same i n, trivial⟩, ?_⟩
  intro progress
  exact progress existence (.cons (j := distinction) ⟨rfl, rfl⟩
    (.cons (j := logic) ⟨rfl, rfl⟩ (.cons (j := possibility) ⟨rfl, rfl⟩
      (.one ⟨rfl, rfl⟩))))

end Four

end JustificationDescent
