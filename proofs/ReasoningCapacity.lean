import Std

/-!
# What must survive until the question arrives?

The encoder sees x once. The decoder gets only the saved state and a later
question q. Both functions are total and deterministic. Correctness means
success for every (x, q), with any answer allowed by the task. A restriction
to admissible pairs can be expressed by allowing all answers on other pairs.
Only the number of possible saved states is charged here.
-/
namespace ReasoningCapacity

variable {X Q A M V : Type}

abbrev Task (X Q A : Type) := X → Q → A → Prop

def Solves (R : Task X Q A) (encode : X → M) (decode : M → Q → A) : Prop :=
  ∀ x q, R x q (decode (encode x) q)

def Feasible (R : Task X Q A) (M : Type) : Prop :=
  ∃ (encode : X → M) (decode : M → Q → A), Solves R encode decode

/-- One answer has to serve every input mapped to m, for this question. -/
def Common (R : Task X Q A) (encode : X → M) (m : M) (q : Q) (a : A) : Prop :=
  ∀ x, encode x = m → R x q a

variable {R : Task X Q A} {encode : X → M} {decode : M → Q → A}

theorem Solves.common (ok : Solves R encode decode) (m : M) (q : Q) :
    Common R encode m q (decode m q) := by
  rintro x rfl
  exact ok x q

/-- Supplying actual selections makes the decoder construction explicit. -/
theorem solves_of_selection
    (pick : ∀ m q, {a // Common R encode m q a}) :
    Solves R encode (fun m q => (pick m q).val) :=
  fun x q => (pick (encode x) q).property x rfl

/-- The reverse implication uses choice to turn mere existence into a function.
    Unused states also need answers because the decoder is total. -/
theorem decoder_iff_common :
    (∃ d, Solves R encode d) ↔ ∀ m q, ∃ a, Common R encode m q a := by
  constructor
  · rintro ⟨d, ok⟩ m q
    exact ⟨d m q, ok.common m q⟩
  · intro h
    let pick (m : M) (q : Q) : {a // Common R encode m q a} :=
      ⟨Classical.choose (h m q), Classical.choose_spec (h m q)⟩
    exact ⟨_, solves_of_selection pick⟩

section Finite

private def pickFrom (P : A → Prop) [DecidablePred P] :
    (xs : List A) → (∃ a ∈ xs, P a) → {a // P a}
  | [], h => False.elim (by obtain ⟨_, mem, _⟩ := h; exact List.not_mem_nil mem)
  | a :: xs, h =>
    if ok : P a then ⟨a, ok⟩ else
      pickFrom P xs (by
        obtain ⟨b, mem, good⟩ := h
        rcases List.mem_cons.mp mem with eq | tail
        · exact False.elim (ok (eq ▸ good))
        · exact ⟨b, tail, good⟩)

variable [DecidableEq M] (allowed : ∀ x q a, Decidable (R x q a))
    (inputs : List X) (allInputs : ∀ x, x ∈ inputs)
    (actions : List A) (allActions : ∀ a, a ∈ actions)

/-- With exhaustive lists and decidable tests, search for a common action
    on demand. No enumeration of questions or memory states is needed. -/
def finiteSelection (h : ∀ m q, ∃ a, Common R encode m q a)
    (m : M) (q : Q) : {a // Common R encode m q a} := by
  letI := allowed
  letI : DecidablePred (Common R encode m q) := fun a =>
    decidable_of_iff (∀ x ∈ inputs, encode x = m → R x q a)
      ⟨fun ok x => ok x (allInputs x), fun ok x _ => ok x⟩
  apply pickFrom _ actions
  obtain ⟨a, ok⟩ := h m q
  exact ⟨a, allActions a, ok⟩

include allowed allInputs allActions in
theorem finite_decoder_iff_common :
    (∃ d, Solves R encode d) ↔ ∀ m q, ∃ a, Common R encode m q a := by
  constructor
  · rintro ⟨d, ok⟩ m q
    exact ⟨d m q, ok.common m q⟩
  · intro h
    exact ⟨_, solves_of_selection
      (finiteSelection allowed inputs allInputs actions allActions h)⟩

end Finite

/-- With M = Fin k, the least feasible k is the least number of cells
    with a common answer to each question. Empty cells are permitted. -/
theorem feasible_iff_cells :
    Feasible R M ↔ ∃ e : X → M, ∀ m q, ∃ a, Common R e m q a :=
  exists_congr fun _ => decoder_iff_common

/-- Dually, each state supplies one complete answer sheet. The sheets have
    to cover all inputs. Choosing a covering sheet per input uses choice. -/
theorem feasible_iff_cover :
    Feasible R M ↔ ∃ sheet : M → Q → A, ∀ x, ∃ m, ∀ q, R x q (sheet m q) := by
  constructor
  · rintro ⟨e, d, ok⟩
    exact ⟨d, fun x => ⟨e x, ok x⟩⟩
  · rintro ⟨d, cover⟩
    obtain ⟨e, ok⟩ := Classical.axiomOfChoice cover
    exact ⟨e, d, ok⟩

/-- If only a view is visible initially, each selected state must work
    for all inputs giving that view. This reduction needs no choice. -/
def onView (R : Task X Q A) (view : X → V) : Task V Q A :=
  fun v q a => ∀ x, view x = v → R x q a

theorem via_view_iff (view : X → V) :
    (∃ (e : V → M) (d : M → Q → A), Solves R (e ∘ view) d) ↔
      Feasible (onView R view) M := by
  constructor
  · rintro ⟨e, d, ok⟩
    refine ⟨e, d, ?_⟩
    rintro _ q x rfl
    exact ok x q
  · rintro ⟨e, d, ok⟩
    exact ⟨e, d, fun x q => ok (view x) q x rfl⟩

/-- A necessary pairwise test. The example below disproves its converse. -/
theorem Solves.pair (ok : Solves R encode decode) {x y : X}
    (same : encode x = encode y) (q : Q) :
    ∃ a, R x q a ∧ R y q a :=
  ⟨_, ok x q, ok.common _ q y same.symm⟩

/-- For a unique required answer, a state can merge only identical rows. -/
theorem row_eq {answer : X → Q → A}
    (ok : Solves (fun x q a => a = answer x q) encode decode)
    {x y : X} (same : encode x = encode y) : answer x = answer y := by
  funext q
  obtain ⟨a, hx, hy⟩ := ok.pair same q
  exact hx.symm.trans hy

/-- For arbitrary vectors, every coordinate is a possible later question.
    A successful encoding is injective even over infinite index sets. -/
theorem lookup_injective {e : (Q → A) → M}
    (ok : Solves (fun x q a => a = x q) e decode)
    {x y} (same : e x = e y) : x = y :=
  row_eq (answer := id) ok same

theorem lookup_store_all :
    Solves (fun (x : Q → A) q a => a = x q) id id :=
  fun _ _ => rfl

-- Remove f 0 from the codomain and close the gap. This gives a smaller
-- injection without using a cardinality library or a decidability oracle.
private theorem fin_le_of_injection {n m : Nat} (f : Fin n → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have away (i : Fin n) : f i.succ ≠ f 0 :=
        fun eq => i.succ_ne_zero (inj _ _ eq)
      let g (i : Fin n) : Fin m :=
        ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
          by have := away i; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j eq
      apply Fin.succ_inj.mp
      apply inj
      have hi := away i
      have hj := away j
      have vals := congrArg Fin.val eq
      dsimp only [g] at vals
      split at vals <;> split at vals <;> omega

def bitAt (n : Nat) : Task (BitVec n) (Fin n) Bool :=
  fun x q a => a = x[q.val]

/-- A sharp bound, including n = 0. The unique empty word still needs a state. -/
theorem bitAt_iff (n m : Nat) : Feasible (bitAt n) (Fin m) ↔ 2 ^ n ≤ m := by
  constructor
  · rintro ⟨e, d, ok⟩
    apply fin_le_of_injection (fun i => e (BitVec.ofFin i))
    intro i j same
    have eq : BitVec.ofFin (w := n) i = BitVec.ofFin j := by
      apply BitVec.eq_of_getElem_eq
      intro k hk
      obtain ⟨a, hi, hj⟩ := ok.pair (x := BitVec.ofFin i) (y := BitVec.ofFin j) same ⟨k, hk⟩
      exact Eq.trans (Eq.symm hi) hj
    exact congrArg BitVec.toFin eq
  · intro enough
    refine ⟨fun x => x.toFin.castLE enough, fun s q => (BitVec.ofNat n s.val)[q.val], ?_⟩
    intro x q
    change (BitVec.ofNat n x.toNat)[q.val] = x[q.val]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bitAt_bits_iff (n b : Nat) :
    Feasible (bitAt n) (Fin (2 ^ b)) ↔ n ≤ b := by
  rw [bitAt_iff]
  constructor
  · intro h
    exact Nat.le_of_not_gt fun lt => Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt (by decide) lt) h
  · exact Nat.pow_le_pow_right (by decide)

/-- The timing matters. If the encoder already knows the requested index,
    just its answer can be saved, using two states at every positive width. -/
theorem known_index (n : Nat) :
    ∃ (e : BitVec n → Fin n → Bool) (d : Bool → Fin n → Bool),
      ∀ x q, bitAt n x q (d (e x q) q) :=
  ⟨fun x q => x[q.val], fun b _ => b, fun _ _ => rfl⟩

namespace Triple

/-- Each input forbids just its own label. The allowed sets are
    {1,2}, {0,2}, {0,1}. -/
def allowed : Task (Fin 3) Unit (Fin 3) := fun x _ a => a ≠ x

theorem pairwise : ∀ x y q, ∃ a, allowed x q a ∧ allowed y q a := by
  intro x y _
  unfold allowed
  by_cases hx : x = 0
  · by_cases hy : y = 1
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨1, by omega, Ne.symm hy⟩
  by_cases hy : y = 0
  · by_cases hx' : x = 1
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨1, Ne.symm hx', by omega⟩
  exact ⟨0, Ne.symm hx, Ne.symm hy⟩

theorem no_common : ¬ ∃ a, ∀ x, allowed x () a := by
  rintro ⟨a, ok⟩
  exact ok a rfl

/-- The full cell fails, while a two-cell partition succeeds. -/
theorem states_iff (m : Nat) : Feasible allowed (Fin m) ↔ 2 ≤ m := by
  constructor
  · rintro ⟨e, d, ok⟩
    have diff : e (d (e 0) ()) ≠ e 0 := by
      intro same
      exact ok.common (e 0) () _ same rfl
    omega
  · intro enough
    refine ⟨fun x => if x = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩,
      fun s _ => if s.val = 0 then 1 else 0, ?_⟩
    intro x _
    by_cases h : x = 0
    · simp [allowed, h]
    · simp [allowed, h, Ne.symm h]

end Triple
end ReasoningCapacity
