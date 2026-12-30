import Std

/- The upper-subset inversion in fixed_families. Each operator in the
   population contributes once per occurrence. The incidence relation can
   be arbitrary. Monotonicity plays no role in this counting argument. -/
namespace JustificationCensus
open scoped Classical
noncomputable section

variable {A X : Type}
abbrev Family (X : Type) := X → Prop

def tally (xs : List A) (p : A → Prop) : Nat :=
  (xs.filter fun a => decide (p a)).length

theorem tally_split (xs : List A) (p q : A → Prop) :
    tally xs p = tally xs (fun a => p a ∧ ¬ q a) + tally xs (fun a => p a ∧ q a) := by
  unfold tally
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp at ih
    by_cases h : p a <;> by_cases k : q a <;> simp [List.filter_cons, h, k] <;> omega

variable (hit : A → X → Prop) (xs : List A)

/-- Every member of s is required. On processed states the converse also holds. -/
def matchesOn (done : List X) (s : Family X) (a : A) : Prop :=
  (∀ y, s y → hit a y) ∧ (∀ y, y ∈ done → hit a y → s y)

def row (done : List X) (s : Family X) : Nat := tally xs (matchesOn hit done s)
def add (x : X) (s : Family X) : Family X := fun y => s y ∨ y = x

theorem partition (done : List X) (x : X) (s : Family X)
    (fresh : x ∉ done) (absent : ¬ s x) :
    row hit xs done s = row hit xs (x :: done) s + row hit xs done (add x s) := by
  have without : matchesOn hit (x :: done) s =
      (fun a => matchesOn hit done s a ∧ ¬ hit a x) := by
    funext a
    apply propext
    constructor
    · rintro ⟨h,k⟩
      exact ⟨⟨h, fun y hy => k y (List.mem_cons_of_mem _ hy)⟩,
             fun hx => absent (k x (by simp) hx)⟩
    · rintro ⟨⟨h,k⟩,n⟩
      refine ⟨h, fun y hy v => ?_⟩
      rcases List.mem_cons.mp hy with rfl | h'
      · exact (n v).elim
      · exact k y h' v
  have withX : matchesOn hit done (add x s) =
      (fun a => matchesOn hit done s a ∧ hit a x) := by
    funext a
    apply propext
    constructor
    · rintro ⟨h,k⟩
      refine ⟨⟨fun y hy => h y (.inl hy), fun y hy v => ?_⟩, h x (.inr rfl)⟩
      exact (k y hy v).resolve_right (fun e => fresh (e ▸ hy))
    · rintro ⟨⟨h,k⟩,v⟩
      refine ⟨fun y hy => ?_, fun y hy u => .inl (k y hy u)⟩
      rcases hy with h' | rfl
      · exact h y h'
      · exact v
  unfold row
  rw [without, withX]
  exact tally_split xs _ (fun a => hit a x)

/-- Entries containing x remain unchanged, so each subtraction can read its
    second operand from the same array in any traversal order. -/
def sweep (x : X) (h : Family X → Nat) (s : Family X) : Nat :=
  if s x then h s else h s - h (add x s)

theorem no_underflow (done : List X) (x : X) (s : Family X)
    (fresh : x ∉ done) (absent : ¬ s x) :
    row hit xs done (add x s) ≤ row hit xs done s := by
  rw [partition hit xs done x s fresh absent]
  omega

theorem sweep_correct (done : List X) (x : X) (fresh : x ∉ done) :
    sweep x (row hit xs done) = row hit xs (x :: done) := by
  funext s
  unfold sweep
  split
  next h =>
    have eq : matchesOn hit (x :: done) s = matchesOn hit done s := by
      funext a
      simp [matchesOn, h]
    simp [row, eq]
  next h =>
    rw [partition hit xs done x s fresh h]
    omega

theorem partial_inversion (bits : List X) (once : bits.Nodup) :
    bits.foldr sweep (row hit xs []) = row hit xs bits := by
  induction bits with
  | nil => rfl
  | cons x ys ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp once
    rw [List.foldr_cons, ih tail, sweep_correct hit xs ys x fresh]

theorem exact_inversion (bits : List X) (once : bits.Nodup) (cover : ∀ x, x ∈ bits)
    (initial : Family X → Nat) (start : ∀ s, initial s = tally xs (fun a => ∀ x, s x → hit a x))
    (s : Family X) :
    bits.foldl (fun h x => sweep x h) initial s =
      tally xs (fun a => ∀ x, hit a x ↔ s x) := by
  have base : initial = row hit xs [] := by
    funext t
    rw [start]
    unfold row
    congr 1
    funext a
    simp [matchesOn]
  rw [base, ← List.foldr_reverse, partial_inversion hit xs bits.reverse
      ((List.reverse_perm bits).nodup_iff.mpr once)]
  unfold row
  congr 1
  funext a
  apply propext
  exact ⟨fun ⟨h,k⟩ x => ⟨k x (List.mem_reverse.mpr (cover x)), h x⟩,
         fun h => ⟨fun x => (h x).mpr, fun x _ => (h x).mp⟩⟩

theorem fixed_families (ops : List (X → X)) (bits : List X)
    (once : bits.Nodup) (cover : ∀ x, x ∈ bits) (s : Family X) :
    bits.foldl (fun h x => sweep x h)
      (fun t => tally ops (fun f => ∀ x, t x → f x = x)) s =
      tally ops (fun f => ∀ x, f x = x ↔ s x) :=
  exact_inversion (fun f x => f x = x) ops bits once cover _ (fun _ => rfl) s


/- The product in extensions. Each coordinate has a predicate on a column,
   for example agreement with the identity on all the required states. -/
def accepts : List (A → Prop) → List A → Prop
  | [], [] => True
  | p :: ps, a :: rest => p a ∧ accepts ps rest
  | _, _ => False

def tuples (tables : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => tables.flatMap fun a => (tuples tables n).map (a :: ·)

theorem prefix_count (tables : List A) (tails : List (List A))
    (p : A → Prop) (ps : List (A → Prop)) :
    tally (tables.flatMap fun a => tails.map (a :: ·)) (accepts (p :: ps)) =
      tally tables p * tally tails (accepts ps) := by
  induction tables with
  | nil => simp [tally]
  | cons a as ih =>
    have one : tally (tails.map (a :: ·)) (accepts (p :: ps)) =
        if p a then tally tails (accepts ps) else 0 := by
      by_cases h : p a <;> simp [tally, List.filter_map, Function.comp_def, accepts, h]
    have append (l r : List (List A)) :
        tally (l ++ r) (accepts (p :: ps)) =
          tally l (accepts (p :: ps)) + tally r (accepts (p :: ps)) := by
      simp [tally, List.filter_append]
    rw [List.flatMap_cons, append, one, ih]
    by_cases h : p a <;> simp [tally, List.filter_cons, h, Nat.add_mul, Nat.add_comm]

theorem extensions (tables : List A) (ps : List (A → Prop)) :
    tally (tuples tables ps.length) (accepts ps) =
      ps.foldr (fun p n => tally tables p * n) 1 := by
  induction ps with
  | nil => simp [tuples, tally, accepts]
  | cons p ps ih =>
    rw [List.length_cons, tuples, prefix_count, ih, List.foldr_cons]

/-- A positive clause for i has a premise set u. All members of u must
    hold. Different clauses for the same conclusion are alternatives.
    In an infinite domain the premise sets need not be finite. -/
def derives (rules : X → Family X → Prop) (s : Family X) (i : X) :=
  ∃ u, rules i u ∧ ∀ x, u x → s x

theorem positive_representation (F : Family X → Family X) :
    (∀ s t, (∀ x, s x → t x) → ∀ i, F s i → F t i) ↔
      ∃ rules, ∀ s i, F s i ↔ derives rules s i := by
  constructor
  · intro mono
    refine ⟨fun i u => F u i, fun s i => ⟨fun h => ⟨s, h, fun _ v => v⟩, ?_⟩⟩
    rintro ⟨u, h, sub⟩
    exact mono u s sub i h
  · rintro ⟨rules, eq⟩ s t sub i h
    obtain ⟨u, hu, fits⟩ := (eq s i).mp h
    exact (eq t i).mpr ⟨u, hu, fun x v => sub x (fits x v)⟩

end
end JustificationCensus
