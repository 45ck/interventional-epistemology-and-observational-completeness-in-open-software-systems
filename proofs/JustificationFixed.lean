import Std

/- A claim is an index. A predicate records the claims currently accepted.
   F supplies the next predicate. Monotonicity means that giving F more
   claims never removes an output. No enumeration, choice of a distinguished
   claim, finite derivation property or continuity is assumed in the general
   results. Equality of predicates below means pointwise equivalence.

   Grounding.lean interprets a particular positive rule system. Here the
   operator is arbitrary. Its fixed points describe agreement with the rule,
   without any assumption that the rule is true of the external world. -/
namespace JustificationFixed

universe u
variable {C : Type u}
abbrev Claims (C : Type u) := C → Prop
abbrev Operator (C : Type u) := Claims C → Claims C
def empty : Claims C := fun _ => False
def full : Claims C := fun _ => True
def Sub (s t : Claims C) := ∀ x, s x → t x
def Same (s t : Claims C) := ∀ x, s x ↔ t x

variable (F : Operator C)
def Monotone := ∀ {s t}, Sub s t → Sub (F s) (F t)
def Pre (s : Claims C) := Sub (F s) s
def Post (s : Claims C) := Sub s (F s)
def Fixed (s : Claims C) := Same s (F s)
def Unique := ∀ s t, Fixed F s → Fixed F t → Same s t
def NoSource := ∀ x, ¬ F empty x

/-- Intersection of all pre-fixed predicates and union of all post-fixed ones. -/
def least (x : C) := ∀ s, Pre F s → s x
def greatest (x : C) := ∃ s, Post F s ∧ s x

theorem below_pre {s : Claims C} (h : Pre F s) : Sub (least F) s :=
  fun _ hx => hx s h

theorem above_post {s : Claims C} (h : Post F s) : Sub s (greatest F) :=
  fun _ hx => ⟨s, h, hx⟩

theorem fixed_pre {s : Claims C} (h : Fixed F s) : Pre F s :=
  fun x => (h x).mpr

theorem fixed_post {s : Claims C} (h : Fixed F s) : Post F s :=
  fun x => (h x).mp

variable (m : Monotone F)
include m

theorem map_same {s t : Claims C} (h : Same s t) : Same (F s) (F t) :=
  fun x => ⟨m (fun i => (h i).mp) x, m (fun i => (h i).mpr) x⟩

theorem least_fixed : Fixed F (least F) := by
  have h : Pre F (least F) :=
    fun x hx s hs => hs x (m (below_pre F hs) x hx)
  exact fun x => ⟨below_pre F (s := F (least F)) (m h) x, h x⟩

theorem greatest_fixed : Fixed F (greatest F) := by
  have h : Post F (greatest F) := by
    rintro x ⟨s, hs, hx⟩
    exact m (above_post F hs) x (hs x hx)
  exact fun x => ⟨h x, above_post F (s := F (greatest F)) (m h) x⟩

theorem least_iff_every_fixed (x : C) :
    least F x ↔ ∀ s, Fixed F s → s x :=
  ⟨fun hx _ hs => hx _ (fixed_pre F hs), fun h => h _ (least_fixed F m)⟩

theorem greatest_iff_some_fixed (x : C) :
    greatest F x ↔ ∃ s, Fixed F s ∧ s x := by
  constructor
  · exact fun hx => ⟨_, greatest_fixed F m, hx⟩
  · rintro ⟨s, hs, hx⟩
    exact above_post F (fixed_post F hs) x hx

/-- The least solution itself supplies a common witness. This exchange of
    quantifiers need not hold for arbitrary families of interpretations. -/
theorem forced_witness_iff :
    (∀ s, Fixed F s → ∃ x, s x) ↔ ∃ x, ∀ s, Fixed F s → s x := by
  constructor
  · intro all
    obtain ⟨x, hx⟩ := all _ (least_fixed F m)
    exact ⟨x, (least_iff_every_fixed F m x).mp hx⟩
  · rintro ⟨x, hx⟩ s hs
    exact ⟨x, hx s hs⟩

theorem unique_iff : Unique F ↔ Same (least F) (greatest F) := by
  constructor
  · exact fun h => h _ _ (least_fixed F m) (greatest_fixed F m)
  · intro eq s t hs ht x
    have force {p q : Claims C} (hp : Fixed F p) (hq : Fixed F q) (hx : p x) : q x :=
      below_pre F (fixed_pre F hq) x ((eq x).mpr (above_post F (fixed_post F hp) x hx))
    exact ⟨force hs ht, force ht hs⟩

/-- A unique full solution means that even the least solution is full.
    This says nothing about whether the carrier itself is inhabited. -/
theorem unique_full_iff :
    (Fixed F full ∧ Unique F) ↔ ∀ s, Pre F s → ∀ x, s x := by
  constructor
  · rintro ⟨top, uniq⟩ s hs x
    exact below_pre F hs x ((uniq _ _ top (least_fixed F m) x).mp trivial)
  · intro all
    have l (x : C) : least F x := fun s hs => all s hs x
    have g := above_post F (fixed_post F (least_fixed F m))
    exact ⟨fun x => ⟨fun _ => m (s := least F) (fun _ _ => trivial) x
      ((least_fixed F m x).mp (l x)), fun _ => trivial⟩,
      (unique_iff F m).mpr (fun x => ⟨g x, fun _ => l x⟩)⟩

/-- The negative formulation needs stability of least membership to recover
    the positive one. Decidable membership suffices. -/
theorem unique_full_iff_no_proper_pre (stable : ∀ x, (¬ ¬ least F x) → least F x) :
    (Fixed F full ∧ Unique F) ↔ ¬ ∃ s, Pre F s ∧ ∃ x, ¬ s x := by
  refine (unique_full_iff F m).trans ⟨?_, ?_⟩
  · rintro all ⟨s, hs, x, omitX⟩
    exact omitX (all s hs x)
  · intro no s hs x
    exact below_pre F hs x (stable x (fun h =>
      no ⟨_, fixed_pre F (least_fixed F m), x, h⟩))

omit m in
theorem no_source_iff_empty_fixed : NoSource F ↔ Fixed F empty :=
  ⟨fun h x => ⟨False.elim, h x⟩, fun h x => (h x).mpr⟩

theorem no_source_iff_empty_least : NoSource F ↔ Same (least F) empty := by
  constructor
  · exact fun h x => ⟨below_pre F (s := empty) h x, False.elim⟩
  · intro eq x hx
    exact (eq x).mp ((least_fixed F m x).mpr (m (fun _ h => False.elim h) x hx))

/-- Even if the supporting predicate is only post-fixed, a fixed solution
    contains every one of its claims. The empty solution still omits them. -/
theorem self_support_with_no_source (zero : NoSource F) {s : Claims C}
    (support : Post F s) (inhabited : ∃ x, s x) :
    Fixed F empty ∧ Fixed F (greatest F) ∧ Sub s (greatest F) ∧ ¬ Unique F := by
  have bot := (no_source_iff_empty_fixed F).mp zero
  have top := greatest_fixed F m
  have sub := above_post F support
  refine ⟨bot, top, sub, ?_⟩
  obtain ⟨x, hx⟩ := inhabited
  exact fun uniq => (uniq _ _ top bot x).mp (sub x hx)

/-- When the first step can be searched, forced nonemptiness is exactly
    a successful first step. One need not compute later stages to test it. -/
theorem finite_source_iff (xs : List C) (cover : ∀ x, x ∈ xs)
    (d : DecidablePred (F empty)) :
    (∀ s, Fixed F s → ∃ x, s x) ↔ ∃ x, F empty x := by
  constructor
  · intro all
    have scan (ys : List C) : (∃ x, F empty x) ∨ (∀ x, x ∈ ys → ¬ F empty x) := by
      induction ys with
      | nil => exact .inr (fun _ h => nomatch h)
      | cons i ys ih =>
        rcases ih with some | none
        · exact .inl some
        · cases d i with
          | isTrue hi => exact .inl ⟨i, hi⟩
          | isFalse hi =>
            right
            intro x mem
            cases mem with
            | head => exact hi
            | tail _ h => exact none x h
    rcases scan xs with some | none
    · exact some
    · have zero : NoSource F := fun x => none x (cover x)
      obtain ⟨_, bad⟩ := all _ ((no_source_iff_empty_fixed F).mp zero)
      exact False.elim bad
  · rintro ⟨x, hx⟩ s hs
    exact ⟨x, (hs x).mpr (m (fun _ h => False.elim h) x hx)⟩

def Gap (x : C) := greatest F x ∧ ¬ least F x

/-- The two extremes witness every disagreement that any two solutions
    could witness. This does not assert independent choice at each index. -/
theorem gap_iff_disagreement (x : C) :
    Gap F x ↔ ∃ p q, Fixed F p ∧ Fixed F q ∧ p x ∧ ¬ q x := by
  constructor
  · exact fun h => ⟨_, _, greatest_fixed F m, least_fixed F m, h⟩
  · rintro ⟨p, q, hp, hq, px, qx⟩
    exact ⟨above_post F (fixed_post F hp) x px, fun h => qx (h q (fixed_pre F hq))⟩

/- Remove the forced claims and the impossible ones. Restriction and
   restoration then give inverse maps on fixed points. The only case split
   needed is whether a claim in the greatest solution is already forced. -/

abbrev Unsettled := {x // Gap F x}
def Split := ∀ x, greatest F x → least F x ∨ ¬ least F x
def restrict (s : Claims C) : Claims (Unsettled F) := fun x => s x.val
def restore (r : Claims (Unsettled F)) : Claims C :=
  fun x => least F x ∨ ∃ h : Gap F x, r ⟨x, h⟩
def residual : Operator (Unsettled F) := fun r => restrict F (F (restore F r))

omit m in
theorem restrict_restore (r : Claims (Unsettled F)) :
    Same (restrict F (restore F r)) r := by
  intro x
  constructor
  · rintro (l | ⟨_, h⟩)
    · exact (x.property.2 l).elim
    · exact h
  · exact fun h => .inr ⟨x.property, h⟩

omit m in
theorem restore_restrict (split : Split F) {s : Claims C} (fixed : Fixed F s) :
    Same (restore F (restrict F s)) s := by
  intro x
  constructor
  · rintro (l | ⟨_, h⟩)
    · exact l _ (fixed_pre F fixed)
    · exact h
  · intro h
    have g := above_post F (fixed_post F fixed) x h
    exact (split x g).elim Or.inl (fun nl => .inr ⟨⟨g, nl⟩, h⟩)

theorem residual_monotone : Monotone (residual F) := by
  intro p q h x
  apply m (s := restore F p) (t := restore F q) _ x.val
  rintro i (l | ⟨g, hi⟩)
  · exact .inl l
  · exact .inr ⟨g, h ⟨i, g⟩ hi⟩

theorem restrict_fixed (split : Split F) {s : Claims C} (fixed : Fixed F s) :
    Fixed (residual F) (restrict F s) :=
  fun x => (fixed x.val).trans (map_same F m (restore_restrict F split fixed) x.val).symm

theorem restore_fixed_iff (split : Split F) (r : Claims (Unsettled F)) :
    Fixed F (restore F r) ↔ Fixed (residual F) r := by
  constructor
  · exact fun fixed x => (restrict_restore F r x).symm.trans (fixed x.val)
  · intro fixed x
    have low : Sub (least F) (restore F r) := fun _ => Or.inl
    have high : Sub (restore F r) (greatest F) := by
      rintro i (l | ⟨g, _⟩)
      · exact l _ (fixed_pre F (greatest_fixed F m))
      · exact g.1
    have atPossible (g : greatest F x) : restore F r x ↔ F (restore F r) x := by
      rcases split x g with l | nl
      · exact ⟨fun _ => m low x ((least_fixed F m x).mp l), fun _ => low x l⟩
      · exact (restrict_restore F r ⟨x, g, nl⟩).trans (fixed ⟨x, g, nl⟩)
    exact ⟨fun h => (atPossible (high x h)).mp h,
      fun h => (atPossible ((greatest_fixed F m x).mpr (m high x h))).mpr h⟩

/-- After removing everything forced or impossible, the empty assignment
    and the full assignment both solve the remaining equations. -/
theorem residual_extremes (split : Split F) :
    Fixed (residual F) empty ∧ Fixed (residual F) full := by
  have transfer {p q : Claims (Unsettled F)} (fixed : Fixed (residual F) p)
      (eq : Same p q) : Fixed (residual F) q :=
    fun x => (eq x).symm.trans
      ((fixed x).trans (map_same (residual F) (residual_monotone F m) eq x))
  exact ⟨transfer (restrict_fixed F m split (least_fixed F m))
      (fun x => ⟨x.property.2, False.elim⟩),
    transfer (restrict_fixed F m split (greatest_fixed F m))
      (fun x => ⟨fun _ => trivial, fun _ => x.property.1⟩)⟩

/- Finite convergence. The cover may contain duplicates. The number of
   entries, including repetitions, still bounds the number of strict changes.
   Only membership along the requested trajectory needs to be decidable. -/

def iterate (seed : Claims C) : Nat → Claims C
  | 0 => seed
  | n+1 => F (iterate seed n)

theorem iter_sub {s t : Claims C} (h : Sub s t) (n : Nat) :
    Sub (iterate F s n) (iterate F t n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact m ih

theorem iter_step {s : Claims C} (n : Nat) :
    Same (iterate F (F s) n) (iterate F s (n+1)) := by
  induction n with
  | zero => exact fun _ => Iff.rfl
  | succ _ ih => exact map_same F m ih

omit m in
private theorem bit_order {a b : Bool} :
    (a = true → b = true) ↔ a.toNat ≤ b.toNat := by
  cases a <;> cases b
  · exact ⟨fun _ => Nat.le_refl _, fun _ h => nomatch h⟩
  · exact ⟨fun _ => Nat.zero_le _, fun _ _ => rfl⟩
  · exact ⟨fun h => (nomatch h rfl), fun h => (Nat.not_succ_le_zero 0 h).elim⟩
  · exact ⟨fun _ => Nat.le_refl _, fun _ _ => rfl⟩

private def tally (p : C → Bool) : List C → Nat
  | [] => 0
  | i :: xs => tally p xs + (p i).toNat

omit m in
private theorem tally_bound (p : C → Bool) (xs : List C) : tally p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i _ ih =>
    exact Nat.add_le_add ih (bit_order (a := p i) (b := true) |>.mp (fun _ => rfl))

omit m in
private theorem tally_order {p q : C → Bool} (incl : ∀ x, p x = true → q x = true)
    (xs : List C) : tally p xs ≤ tally q xs ∧
      (tally q xs ≤ tally p xs → ∀ x, x ∈ xs → q x = true → p x = true) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _, fun _ _ h => nomatch h⟩
  | cons i xs ih =>
    have hi := bit_order.mp (incl i)
    refine ⟨Nat.add_le_add ih.1 hi, ?_⟩
    intro rev x mem
    cases mem with
    | head =>
      exact bit_order.mpr (Nat.le_of_not_gt fun lt =>
        Nat.not_le_of_gt (Nat.add_lt_add_left lt _)
          (Nat.le_trans (Nat.add_le_add_right ih.1 _) rev))
    | tail _ rest =>
      exact ih.2 (Nat.le_of_not_gt fun lt =>
        Nat.not_le_of_gt (Nat.add_lt_add_right lt _)
          (Nat.le_trans (Nat.add_le_add_left hi _) rev)) x rest

private def count (xs : List C) {p : Claims C} (d : DecidablePred p) :=
  tally (fun x => @decide (p x) (d x)) xs

omit m in
private theorem count_reflects {s t : Claims C} (h : Sub s t)
    (xs : List C) (cover : ∀ x, x ∈ xs) (ds : DecidablePred s) (dt : DecidablePred t)
    (rev : count xs dt ≤ count xs ds) : Sub t s := by
  letI := ds
  letI := dt
  have h' : ∀ x, decide (s x) = true → decide (t x) = true :=
    fun x hx => decide_eq_true (h x (of_decide_eq_true hx))
  exact fun x hx =>
    of_decide_eq_true ((tally_order h' xs).2 rev x (cover x) (decide_eq_true hx))

/-- A persistent fixed point or at least one unit of progress per step. -/
private theorem finite_bound (s : Claims C) (N : Nat) (rank : Nat → Nat)
    (bounded : ∀ n, rank n ≤ N)
    (stop : ∀ n, rank (n+1) ≤ rank n → Fixed F (iterate F s n)) :
    Fixed F (iterate F s N) := by
  have progress (n : Nat) : n ≤ rank n ∨ Fixed F (iterate F s n) := by
    induction n with
    | zero => exact .inl (Nat.zero_le _)
    | succ n ih =>
      rcases ih with h | h
      · rcases Nat.lt_or_ge (rank n) (rank (n+1)) with lt | ge
        · exact .inl (Nat.le_trans (Nat.succ_le_succ h) lt)
        · exact .inr (map_same F m (stop n ge))
      · exact .inr (map_same F m h)
  rcases progress N with h | h
  · exact stop N (Nat.le_trans (bounded _) h)
  · exact h

theorem finite_least (xs : List C) (cover : ∀ x, x ∈ xs)
    (d : ∀ n, DecidablePred (iterate F empty n)) :
    Same (iterate F empty xs.length) (least F) := by
  have fixed : Fixed F (iterate F empty xs.length) := by
    apply finite_bound F m empty xs.length (fun n => count xs (d n))
      (fun _ => tally_bound _ _)
    intro n rev
    have inc : Sub (iterate F empty n) (iterate F empty (n+1)) :=
      fun x hx => (iter_step F m (s := empty) n x).mp
        (iter_sub F m (fun _ h => False.elim h) n x hx)
    exact fun x => ⟨inc x, count_reflects inc xs cover (d n) (d (n+1)) rev x⟩
  have bound (n : Nat) : Sub (iterate F empty n) (least F) := by
    induction n with
    | zero => exact fun _ h => False.elim h
    | succ _ ih => exact fun x hx => (least_fixed F m x).mpr (m ih x hx)
  exact fun x => ⟨bound _ x, below_pre F (fixed_pre F fixed) x⟩

theorem finite_greatest (xs : List C) (cover : ∀ x, x ∈ xs)
    (d : ∀ n, DecidablePred (iterate F full n)) :
    Same (iterate F full xs.length) (greatest F) := by
  have fixed : Fixed F (iterate F full xs.length) := by
    apply finite_bound F m full xs.length (fun n => xs.length - count xs (d n))
      (fun _ => Nat.sub_le _ _)
    intro n rev
    have dec : Sub (iterate F full (n+1)) (iterate F full n) :=
      fun x hx => iter_sub F m (fun _ _ => trivial) n x
        ((iter_step F m (s := full) n x).mpr hx)
    have le : count xs (d n) ≤ count xs (d (n+1)) :=
      Nat.le_of_sub_le_sub_left (tally_bound _ _) rev
    exact fun x => ⟨count_reflects dec xs cover (d (n+1)) (d n) le x, dec x⟩
  have bound (n : Nat) : Sub (greatest F) (iterate F full n) := by
    induction n with
    | zero => exact fun _ _ => trivial
    | succ _ ih => exact fun x hx => m ih x ((greatest_fixed F m x).mp hx)
  exact fun x => ⟨above_post F (fixed_post F fixed) x, bound _ x⟩

theorem finite_split (xs : List C) (cover : ∀ x, x ∈ xs)
    (d : ∀ n, DecidablePred (iterate F empty n)) : Split F := by
  intro x _
  have eq := finite_least F m xs cover d x
  cases d xs.length x with
  | isTrue h => exact .inl (eq.mp h)
  | isFalse h => exact .inr (fun hx => h (eq.mpr hx))

theorem finite_unique_iff (xs : List C) (cover : ∀ x, x ∈ xs)
    (lo : ∀ n, DecidablePred (iterate F empty n))
    (hi : ∀ n, DecidablePred (iterate F full n)) :
    Unique F ↔ Same (iterate F empty xs.length) (iterate F full xs.length) := by
  have l := finite_least F m xs cover lo
  have g := finite_greatest F m xs cover hi
  exact (unique_iff F m).trans
    ⟨fun eq x => (l x).trans ((eq x).trans (g x).symm),
     fun eq x => (l x).symm.trans ((eq x).trans (g x))⟩

end JustificationFixed
