import Std

/-!
# Which unary facts can witness existence?

One sort, no equality, constants or functions. The atoms take Boolean
values. The connectives and quantifiers use Lean's logic. A closed formula
uses the unique empty assignment, even when the carrier itself is empty.
The proofs keep a subset described by a predicate separate from a subset
supplied as a Boolean mask.
-/
namespace ExistenceTypes

universe u v

inductive Formula (S : Type) : Type → Type 1 where
  | top {V} : Formula S V
  | bot {V} : Formula S V
  | atom {V} (s : S) (x : V) : Formula S V
  | conj {V} (p q : Formula S V) : Formula S V
  | alt {V} (p q : Formula S V) : Formula S V
  | neg {V} (p : Formula S V) : Formula S V
  | imp {V} (p q : Formula S V) : Formula S V
  | all {V} (p : Formula S (Option V)) : Formula S V
  | ex {V} (p : Formula S (Option V)) : Formula S V

abbrev Sentence (S : Type) := Formula S Empty
abbrev Profile (S : Type) := S → Bool

variable {S V : Type} {X : Type u} {Y : Type v}

-- The newest variable is none. All older bindings survive as some i.
def bind (ρ : V → X) (x : X) : Option V → X
  | none => x
  | some i => ρ i

def holds (I : X → Profile S) {V : Type} (ρ : V → X) : Formula S V → Prop
  | .top => True
  | .bot => False
  | .atom s x => I (ρ x) s = true
  | .conj p q => holds I ρ p ∧ holds I ρ q
  | .alt p q => holds I ρ p ∨ holds I ρ q
  | .neg p => ¬ holds I ρ p
  | .imp p q => holds I ρ p → holds I ρ q
  | .all p => ∀ x, holds I (bind ρ x) p
  | .ex p => ∃ x, holds I (bind ρ x) p

def trueIn (I : X → Profile S) (p : Sentence S) := holds I Empty.elim p

def Same (I : X → Profile S) (J : Y → Profile S) : Prop :=
  (Nonempty X ↔ Nonempty Y) ∧ ∀ p, trueIn I p ↔ trueIn J p

theorem empty_iff {I : X → Profile S} {J : Y → Profile S} (h : Same I J) :
    (¬ Nonempty X) ↔ (¬ Nonempty Y) := not_congr h.1

private theorem extend {f : X → Y} {ρ : V → X} {σ : V → Y}
    (h : ∀ i, f (ρ i) = σ i) (x : X) :
    ∀ i, f (bind ρ x i) = bind σ (f x) i := by
  rintro (_|i)
  · rfl
  · exact h i

theorem transport (I : X → Profile S) (J : Y → Profile S) (f : X → Y)
    (onto : ∀ y, ∃ x, f x = y) (bits : ∀ x s, J (f x) s = I x s)
    (p : Formula S V) (ρ : V → X) (σ : V → Y) (h : ∀ i, f (ρ i) = σ i) :
    holds I ρ p ↔ holds J σ p := by
  induction p with
  | top | bot => exact Iff.rfl
  | atom s x =>
    change I (ρ x) s = true ↔ J (σ x) s = true
    rw [← h x, bits]
  | conj _ _ a b => exact and_congr (a ρ σ h) (b ρ σ h)
  | alt _ _ a b => exact or_congr (a ρ σ h) (b ρ σ h)
  | neg _ a => exact not_congr (a ρ σ h)
  | imp _ _ a b =>
    exact ⟨fun t x => (b ρ σ h).mp (t ((a ρ σ h).mpr x)),
           fun t x => (b ρ σ h).mpr (t ((a ρ σ h).mp x))⟩
  | all _ a =>
    constructor
    · intro t y
      obtain ⟨x,rfl⟩ := onto y
      exact (a _ _ (extend h x)).mp (t x)
    · exact fun t x => (a _ _ (extend h x)).mpr (t (f x))
  | ex _ a =>
    constructor
    · rintro ⟨x,t⟩
      exact ⟨f x, (a _ _ (extend h x)).mp t⟩
    · rintro ⟨y,t⟩
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x, (a _ _ (extend h x)).mpr t⟩

def realised (c : X → Y) (y : Y) : Prop := ∃ x, c x = y

def onRows (read : Y → Profile S) (D : Y → Prop) : Subtype D → Profile S :=
  fun y => read y.val

-- Quantifiers only need a witness for the current row. They never require
-- a simultaneous choice of representatives or an equality test on X.
theorem on_realised_rows (I : X → Profile S) (c : X → Y) (read : Y → Profile S)
    (D : Y → Prop) (rows : ∀ y, D y ↔ realised c y)
    (bits : ∀ x s, read (c x) s = I x s) : Same I (onRows read D) := by
  let f : X → Subtype D := fun x => ⟨c x, (rows _).mpr ⟨x,rfl⟩⟩
  have onto : ∀ y, ∃ x, f x = y := by
    intro y
    obtain ⟨x,h⟩ := (rows _).mp y.property
    exact ⟨x, Subtype.ext h⟩
  constructor
  · constructor
    · exact fun ⟨x⟩ => ⟨f x⟩
    · rintro ⟨y⟩
      obtain ⟨x,_⟩ := onto y
      exact ⟨x⟩
  · exact fun p => transport I (onRows read D) f onto bits p _ _ (fun i => nomatch i)

theorem profile_model (I : X → Profile S) : Same I (onRows id (realised I)) :=
  on_realised_rows I I id (realised I) (fun _ => Iff.rfl) (fun _ _ => rfl)

theorem every_subset (D : Profile S → Prop) (p : Profile S) :
    realised (onRows id D) p ↔ D p := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · exact fun h => ⟨⟨p,h⟩,rfl⟩

-- The same subset must work for the whole theory, even if it is infinite.
def Models (I : X → Profile S) (T : Sentence S → Prop) : Prop :=
  ∀ p, T p → trueIn I p

theorem models_iff {I : X → Profile S} {J : Y → Profile S} (h : Same I J)
    (T : Sentence S → Prop) : Models I T ↔ Models J T :=
  ⟨fun m p t => (h.2 p).mp (m p t), fun m p t => (h.2 p).mpr (m p t)⟩

theorem profile_criterion (T : Sentence S → Prop) :
    (∃ (A : Type) (I : A → Profile S), Models I T) ↔
      ∃ D : Profile S → Prop, Models (onRows id D) T := by
  constructor
  · rintro ⟨_,I,m⟩
    exact ⟨realised I, (models_iff (profile_model I) T).mp m⟩
  · rintro ⟨D,m⟩
    exact ⟨Subtype D, onRows id D, m⟩

section Finite

-- Predicate 0 is the low bit. At each step append the last predicate
-- above the k bits already encoded. A zero-symbol profile has code 0.
def pack : (k : Nat) → Profile (Fin k) → Nat
  | 0, _ => 0
  | k+1, p =>
    let n := pack k (fun i => p i.castSucc)
    if p (Fin.last k) then n + 2 ^ k else n

def bit : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, n, i =>
    if i < k then bit k (if n < 2 ^ k then n else n - 2 ^ k) i
    else if n < 2 ^ k then false else true

theorem pack_lt (k : Nat) (p : Profile (Fin k)) : pack k p < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    have h := ih (fun i => p i.castSucc)
    rw [Nat.pow_succ, Nat.mul_two, pack]
    cases e : p (Fin.last k) with
    | false => exact Nat.lt_add_right _ h
    | true => exact Nat.add_lt_add_right h _

private theorem drop_high_bit (n m : Nat) : n + m - m = n := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub (n + m) m).trans ih

theorem read_pack (k : Nat) (p : Profile (Fin k)) (i : Fin k) :
    bit k (pack k p) i.val = p i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    let low := fun j : Fin k => p j.castSucc
    have smaller := pack_lt k low
    have larger := Nat.not_lt_of_ge (Nat.le_add_left (2 ^ k) (pack k low))
    rw [bit, pack]
    by_cases h : i.val < k
    · rw [if_pos h]
      have prior := ih low ⟨i.val,h⟩
      cases e : p (Fin.last k) with
      | false =>
        change bit k (if pack k low < 2 ^ k then _ else _) i.val = p i
        rw [if_pos smaller]
        exact prior
      | true =>
        change bit k (if pack k low + 2 ^ k < 2 ^ k then _
          else pack k low + 2 ^ k - 2 ^ k) i.val = p i
        rw [if_neg larger, drop_high_bit]
        exact prior
    · rw [if_neg h]
      have last : i = Fin.last k :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt h))
      rw [last]
      cases e : p (Fin.last k) with
      | false => exact if_pos smaller
      | true => exact if_neg larger

variable {k : Nat}

def code (p : Profile (Fin k)) : Fin (2 ^ k) := ⟨pack k p, pack_lt k p⟩
def readCode (j : Fin (2 ^ k)) : Profile (Fin k) := fun i => bit k j.val i.val

private theorem pack_bits (k n : Nat) (bound : n < 2 ^ k) (p : Profile (Fin k))
    (h : ∀ i, p i = bit k n i.val) : pack k p = n := by
  induction k generalizing n with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)).symm
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two] at bound
    rw [pack, h (Fin.last k), Fin.val_last, bit, if_neg (Nat.lt_irrefl k)]
    by_cases lo : n < 2 ^ k
    · rw [if_pos lo]
      apply ih n lo (fun i => p i.castSucc)
      intro i
      rw [h, Fin.coe_castSucc, bit, if_pos i.isLt, if_pos lo]
    · rw [if_neg lo]
      obtain ⟨m,e⟩ := Nat.le.dest (Nat.le_of_not_lt lo)
      rw [Nat.add_comm] at e
      have lowBound : m < 2 ^ k :=
        Nat.lt_of_add_lt_add_right (e.symm ▸ bound : m + 2 ^ k < 2 ^ k + 2 ^ k)
      have lowEq : pack k (fun i => p i.castSucc) = m := by
        apply ih m lowBound
        intro i
        rw [h, Fin.coe_castSucc, bit, if_pos i.isLt, if_neg lo, ← e, drop_high_bit]
      rw [lowEq]
      exact e

theorem code_read (j : Fin (2 ^ k)) : code (readCode j) = j :=
  Fin.ext (pack_bits k j.val j.isLt (readCode j) (fun _ => rfl))

def occupied (I : X → Profile (Fin k)) := realised (fun x => code (I x))

theorem every_code_subset (D : Fin (2 ^ k) → Prop) (j : Fin (2 ^ k)) :
    occupied (onRows readCode D) j ↔ D j := by
  constructor
  · rintro ⟨x,rfl⟩
    change D (code (readCode x.val))
    rw [code_read]
    exact x.property
  · exact fun h => ⟨⟨j,h⟩, code_read j⟩

theorem finite_model (I : X → Profile (Fin k)) :
    Same I (onRows readCode (occupied I)) :=
  on_realised_rows I (fun x => code (I x)) readCode (occupied I)
    (fun _ => Iff.rfl) (fun x => read_pack k (I x))

theorem finite_criterion (T : Sentence (Fin k) → Prop) :
    (∃ (A : Type) (I : A → Profile (Fin k)), Models I T) ↔
      ∃ D : Fin (2 ^ k) → Prop, Models (onRows readCode D) T := by
  constructor
  · rintro ⟨_,I,m⟩
    exact ⟨occupied I, (models_iff (finite_model I) T).mp m⟩
  · rintro ⟨D,m⟩
    exact ⟨Subtype D, onRows readCode D, m⟩

-- Finitely many rows suffice to combine separate yes/no proofs into a
-- single mask. We can eliminate one disjunction at a time inside Prop.
theorem mask_iff {n : Nat} (D : Fin n → Prop) :
    (∃ m : Fin n → Bool, ∀ j, (m j = true ↔ D j)) ↔
      ∀ j, D j ∨ ¬ D j := by
  constructor
  · rintro ⟨m,h⟩ j
    cases e : m j with
    | false => exact Or.inr fun d => Bool.false_ne_true (e.symm.trans ((h j).mpr d))
    | true => exact Or.inl ((h j).mp e)
  · intro h
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨m,hm⟩ := ih (fun i => D i.castSucc) (fun i => h i.castSucc)
      have last : ∃ b : Bool, b = true ↔ D (Fin.last n) := by
        cases h (Fin.last n) with
        | inl d => exact ⟨true, fun _ => d, fun _ => rfl⟩
        | inr d => exact ⟨false, fun e => (Bool.false_ne_true e).elim, fun x => (d x).elim⟩
      obtain ⟨b,hb⟩ := last
      refine ⟨fun i => if t : i.val < n then m ⟨i.val,t⟩ else b, ?_⟩
      intro i
      change (if t : i.val < n then m ⟨i.val,t⟩ else b) = true ↔ D i
      by_cases t : i.val < n
      · rw [dif_pos t]
        exact hm ⟨i.val,t⟩
      · rw [dif_neg t]
        have e : i = Fin.last n :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt t))
        rw [e]
        exact hb

def masked (m : Fin (2 ^ k) → Bool) := onRows readCode (fun j => m j = true)

def Settled (I : X → Profile (Fin k)) : Prop :=
  ∀ j, occupied I j ∨ ¬ occupied I j

theorem masked_settled (m : Fin (2 ^ k) → Bool) : Settled (masked m) :=
  (mask_iff (occupied (masked m))).mp
    ⟨m, fun j => (every_code_subset (fun i => m i = true) j).symm⟩

theorem mask_model (I : X → Profile (Fin k)) (h : Settled I) :
    ∃ m : Fin (2 ^ k) → Bool, Same I (masked m) := by
  obtain ⟨m,rows⟩ := (mask_iff (occupied I)).mpr h
  exact ⟨m, on_realised_rows I (fun x => code (I x)) readCode
    (fun j => m j = true) rows (fun x => read_pack k (I x))⟩

theorem mask_criterion (T : Sentence (Fin k) → Prop) :
    (∃ (A : Type) (I : A → Profile (Fin k)), Settled I ∧ Models I T) ↔
      ∃ m : Fin (2 ^ k) → Bool, Models (masked m) T := by
  constructor
  · rintro ⟨_,I,h,t⟩
    obtain ⟨m,same⟩ := mask_model I h
    exact ⟨m, (models_iff same T).mp t⟩
  · rintro ⟨m,t⟩
    exact ⟨_, masked m, masked_settled m, t⟩

-- Even with no predicate symbols, a mask must say whether the sole row
-- occurs. A carrier can be the subtype of Unit cut out by any proposition.
theorem uniform_masks_iff_excluded_middle :
    (∀ (A : Type) (I : A → Profile (Fin 0)), ∃ m : Fin (2 ^ 0) → Bool,
      Same I (masked m)) ↔ (∀ q : Prop, q ∨ ¬ q) := by
  constructor
  · intro each q
    let A := Subtype (fun _ : Unit => q)
    let j : Fin (2 ^ 0) := ⟨0,Nat.zero_lt_succ _⟩
    obtain ⟨m,same⟩ := each A (fun _ => Fin.elim0)
    cases e : m j with
    | true =>
      obtain ⟨x⟩ := same.1.mpr ⟨⟨j,e⟩⟩
      exact Or.inl x.property
    | false =>
      right
      intro h
      obtain ⟨y⟩ := same.1.mp ⟨⟨(),h⟩⟩
      have unique : y.val = j := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y.val.isLt))
      exact Bool.false_ne_true (e.symm.trans ((congrArg m unique.symm).trans y.property))
  · exact fun em _ I => mask_model I (fun _ => em _)

/-!
## Searching for some model of one sentence

To preserve one given model as a mask, we had to settle its rows. To find
some model, it suffices to rule out failure of a finite search whose
alternatives we can decide. Neither argument presumes a carrier element.
-/

private theorem fin_all {n : Nat} {P : Fin (n + 1) → Prop}
    (low : ∀ j : Fin n, P j.castSucc) (high : P (Fin.last n)) : ∀ i, P i := by
  intro i
  by_cases t : i.val < n
  · exact low ⟨i.val,t⟩
  · have e : i = Fin.last n :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt t))
    rw [e]
    exact high

-- An exhaustive search over a finite disjunction needs no default index.
private theorem fin_split {n : Nat} (P Q : Fin n → Prop) (h : ∀ i, P i ∨ Q i) :
    (∀ i, P i) ∨ ∃ i, Q i := by
  induction n with
  | zero => exact Or.inl (fun i => Fin.elim0 i)
  | succ n ih =>
    cases ih (fun j => P j.castSucc) (fun j => Q j.castSucc) (fun j => h j.castSucc) with
    | inr w =>
      obtain ⟨i,q⟩ := w
      exact Or.inr ⟨i.castSucc,q⟩
    | inl low =>
      cases h (Fin.last n) with
      | inl p => exact Or.inl (fin_all low p)
      | inr q => exact Or.inr ⟨_,q⟩

private theorem subset_split {n : Nat} {D : Fin n → Prop}
    (rows : ∀ i, D i ∨ ¬ D i) (P Q : Subtype D → Prop) (h : ∀ y, P y ∨ Q y) :
    (∀ y, P y) ∨ ∃ y, Q y := by
  have pair : ∀ i, (∀ d : D i, P ⟨i,d⟩) ∨ ∃ d : D i, Q ⟨i,d⟩ := by
    intro i
    cases rows i with
    | inr absent => exact Or.inl (fun d => (absent d).elim)
    | inl d =>
      cases h ⟨i,d⟩ with
      | inl p => exact Or.inl (fun _ => p)
      | inr q => exact Or.inr ⟨d,q⟩
  cases fin_split _ _ pair with
  | inl all => exact Or.inl (fun y => all y.val y.property)
  | inr w =>
    obtain ⟨i,d,q⟩ := w
    exact Or.inr ⟨⟨i,d⟩,q⟩

-- This is double negation, not a claim that arbitrary occurrence is decidable.
theorem cannot_refute_settlement {n : Nat} (D : Fin n → Prop) :
    ¬ ¬ (∀ i, D i ∨ ¬ D i) := by
  induction n with
  | zero => exact fun reject => reject (fun i => Fin.elim0 i)
  | succ n ih =>
    intro reject
    apply ih (fun j => D j.castSucc)
    intro low
    have no : ¬ D (Fin.last n) := fun d => reject (fin_all low (Or.inl d))
    exact reject (fin_all low (Or.inr no))

theorem settled_truth {n : Nat} {D : Fin n → Prop} (rows : ∀ i, D i ∨ ¬ D i)
    (I : Subtype D → Profile S) (p : Formula S V) (ρ : V → Subtype D) :
    holds I ρ p ∨ ¬ holds I ρ p := by
  induction p with
  | top => exact Or.inl True.intro
  | bot => exact Or.inr id
  | atom s x =>
    change (I (ρ x) s = true) ∨ ¬ (I (ρ x) s = true)
    exact Decidable.em _
  | neg _ a =>
    cases a ρ with
    | inl h => exact Or.inr (fun f => f h)
    | inr h => exact Or.inl h
  | conj _ _ a b =>
    cases a ρ with
    | inr np => exact Or.inr (fun t => np t.1)
    | inl hp =>
      cases b ρ with
      | inl hq => exact Or.inl ⟨hp,hq⟩
      | inr nq => exact Or.inr (fun t => nq t.2)
  | alt _ _ a b =>
    cases a ρ with
    | inl hp => exact Or.inl (Or.inl hp)
    | inr np =>
      cases b ρ with
      | inl hq => exact Or.inl (Or.inr hq)
      | inr nq => exact Or.inr (fun t => t.elim np nq)
  | imp _ _ a b =>
    cases a ρ with
    | inr np => exact Or.inl (fun t => (np t).elim)
    | inl hp =>
      cases b ρ with
      | inl hq => exact Or.inl (fun _ => hq)
      | inr nq => exact Or.inr (fun t => nq (t hp))
  | all p a =>
    let P := fun y => holds I (bind ρ y) p
    cases subset_split rows P (fun y => ¬ P y) (fun y => a (bind ρ y)) with
    | inl all => exact Or.inl all
    | inr w =>
      obtain ⟨y,no⟩ := w
      exact Or.inr (fun t => no (t y))
  | ex p a =>
    let P := fun y => holds I (bind ρ y) p
    cases subset_split rows (fun y => ¬ P y) P (fun y => (a (bind ρ y)).symm) with
    | inl no => exact Or.inr (fun ⟨y,t⟩ => no y t)
    | inr w => exact Or.inl w

-- A bit at position j says that the profile with code j occurs.
-- Number 0 represents the empty model, also when k = 0.
def candidate (b : Fin (2 ^ (2 ^ k))) := masked (readCode b)

theorem candidate_truth (b : Fin (2 ^ (2 ^ k))) (p : Sentence (Fin k)) :
    trueIn (candidate b) p ∨ ¬ trueIn (candidate b) p := by
  have rows : ∀ j, readCode b j = true ∨ ¬ readCode b j = true :=
    fun _ => Decidable.em _
  exact settled_truth rows (candidate b) p Empty.elim

theorem numbered_model (I : X → Profile (Fin k)) (h : Settled I) :
    ∃ b : Fin (2 ^ (2 ^ k)), Same I (candidate b) := by
  obtain ⟨m,rows⟩ := (mask_iff (occupied I)).mpr h
  refine ⟨code m, on_realised_rows I (fun x => code (I x)) readCode
    (fun j => readCode (code m) j = true) ?_ (fun x => read_pack k (I x))⟩
  intro j
  have eq : readCode (code m) j = m j := read_pack _ m j
  change readCode (code m) j = true ↔ occupied I j
  rw [eq]
  exact rows j

theorem search_alternatives (p : Sentence (Fin k)) :
    (∃ b : Fin (2 ^ (2 ^ k)), trueIn (candidate b) p) ∨
      (∀ (A : Type u) (I : A → Profile (Fin k)), ¬ trueIn I p) := by
  let good := fun b : Fin (2 ^ (2 ^ k)) => trueIn (candidate b) p
  have test : ∀ b, ¬ good b ∨ good b := fun b => (candidate_truth b p).symm
  cases fin_split (fun b => ¬ good b) good test with
  | inr found => exact Or.inl found
  | inl failed =>
    right
    intro A I hp
    apply cannot_refute_settlement (occupied I)
    intro h
    obtain ⟨b,same⟩ := numbered_model I h
    exact failed b ((same.2 p).mp hp)

/-- For existence of some witness, the finite search is complete with no
    assumption about which profiles occur in the source. The target is one
    sentence, so it also covers any finite conjunction. -/
theorem sentence_criterion (p : Sentence (Fin k)) :
    (∃ (A : Type) (I : A → Profile (Fin k)), trueIn I p) ↔
      ∃ b : Fin (2 ^ (2 ^ k)), trueIn (candidate b) p := by
  constructor
  · rintro ⟨A,I,h⟩
    exact (search_alternatives p).elim id (fun no => (no A I h).elim)
  · rintro ⟨b,t⟩
    exact ⟨_, candidate b, t⟩

theorem inhabited_criterion (p : Sentence (Fin k)) :
    (∃ (A : Type) (I : A → Profile (Fin k)), Nonempty A ∧ trueIn I p) ↔
      ∃ b : Fin (2 ^ (2 ^ k)), trueIn (candidate b) (.conj (.ex .top) p) := by
  apply Iff.trans _ (sentence_criterion (.conj (.ex .top) p))
  constructor
  · rintro ⟨A,I,⟨x⟩,t⟩
    exact ⟨A,I,⟨x,True.intro⟩,t⟩
  · rintro ⟨A,I,⟨x,_⟩,t⟩
    exact ⟨A,I,⟨x⟩,t⟩

/-!
## Arbitrary theories

A theory here can be any predicate on sentences. Even when its only
possible members are two fixed sentences, membership may be unknown.
The proof below uses weak excluded middle on whether a whole theory
holds in a candidate. It gives no decision procedure for that question.
-/

theorem theory_criterion_iff_weak_excluded_middle :
    (∀ (n : Nat) (T : Sentence (Fin n) → Prop),
      (∃ (A : Type) (I : A → Profile (Fin n)), Models I T) ↔
        ∃ b : Fin (2 ^ (2 ^ n)), Models (candidate b) T) ↔
    (∀ q : Prop, ¬ q ∨ ¬ ¬ q) := by
  constructor
  · intro each q
    let existsOne : Sentence (Fin 0) := .ex .top
    let T : Sentence (Fin 0) → Prop := fun p =>
      (q ∧ p = existsOne) ∨ (¬ q ∧ p = .neg existsOne)
    let A := Subtype (fun _ : Unit => q)
    let I : A → Profile (Fin 0) := fun _ => Fin.elim0
    have source : Models I T := by
      rintro p (⟨h,rfl⟩|⟨h,rfl⟩)
      · exact ⟨⟨(),h⟩,True.intro⟩
      · rintro ⟨x,_⟩
        exact h x.property
    obtain ⟨b,model⟩ := (each 0 T).mp ⟨A,I,source⟩
    cases candidate_truth b existsOne with
    | inl yes => exact Or.inr fun no => model (.neg existsOne) (Or.inr ⟨no,rfl⟩) yes
    | inr no => exact Or.inl fun yes => no (model existsOne (Or.inl ⟨yes,rfl⟩))
  · intro weak n T
    constructor
    · rintro ⟨A,I,source⟩
      let good := fun b : Fin (2 ^ (2 ^ n)) => Models (candidate b) T
      cases fin_split (fun b => ¬ good b) (fun b => ¬ ¬ good b) (fun b => weak (good b)) with
      | inl failed =>
        exfalso
        apply cannot_refute_settlement (occupied I)
        intro h
        obtain ⟨b,same⟩ := numbered_model I h
        exact failed b ((models_iff same T).mp source)
      | inr possible =>
        obtain ⟨b,nn⟩ := possible
        refine ⟨b,?_⟩
        intro p hp
        cases candidate_truth b p with
        | inl yes => exact yes
        | inr no => exact (nn (fun model => no (model p hp))).elim
    · rintro ⟨b,t⟩
      exact ⟨_, candidate b, t⟩

end Finite
end ExistenceTypes
