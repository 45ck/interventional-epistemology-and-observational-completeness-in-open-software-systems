import Std

/- E and H index candidate empty and inhabited models. They are
   independent types and may themselves be empty. A forcing proof
   must exhibit an inhabited model and eliminate every empty model. -/
namespace ExistenceSupport

variable {I E H : Type}
def Forces (empty : I → E → Prop) (live : I → H → Prop) :=
  (∃ y, ∀ i, live i y) ∧ ¬ ∃ x, ∀ i, empty i x

def Minimal (empty : I → E → Prop) (live : I → H → Prop) :=
  Forces empty live ∧ ∀ i, ∃ x, ∀ j, j ≠ i → empty j x

/-- A premise set can fail to admit an empty model simply because
    it is inconsistent. Retaining an inhabited model prevents this. -/
theorem forces_iff (empty : I → E → Prop) (live : I → H → Prop) :
    Forces empty live ↔ (∃ y, ∀ i, live i y) ∧ ∀ x, ¬ ∀ i, empty i x :=
  ⟨fun h => ⟨h.1, fun x all => h.2 ⟨x,all⟩⟩,
   fun h => ⟨h.1, fun ⟨x,all⟩ => h.2 x all⟩⟩

theorem no_premises (none : I → False) (empty : I → E → Prop)
    (live : I → H → Prop) :
    Forces empty live ↔ Nonempty H ∧ ¬ Nonempty E := by
  constructor
  · rintro ⟨⟨y,_⟩, no⟩
    exact ⟨⟨y⟩, fun ⟨x⟩ => no ⟨x, fun i => (none i).elim⟩⟩
  · rintro ⟨⟨y⟩, no⟩
    exact ⟨⟨y, fun i => (none i).elim⟩, fun ⟨x,_⟩ => no ⟨x⟩⟩

theorem private_failure (empty : I → E → Prop) (live : I → H → Prop)
    (necessary : Minimal empty live) (i : I) (x : E)
    (rest : ∀ j, j ≠ i → empty j x) [DecidableEq I] : ¬ empty i x := by
  intro ok
  apply necessary.1.2
  refine ⟨x,fun j => ?_⟩
  by_cases same : j = i
  · exact same.symm ▸ ok
  · exact rest j same

/-- The witnesses from deleting different premises are disjoint. -/
theorem distinct_deletions (empty : I → E → Prop) (live : I → H → Prop)
    (necessary : Minimal empty live) [DecidableEq I]
    (w : I → E) (rest : ∀ i j, j ≠ i → empty j (w i)) :
    ∀ i j, w i = w j → i = j := by
  intro i j eq
  by_cases same : i = j
  · exact same
  · have bad := private_failure empty live necessary i (w i) (rest i)
    rw [eq] at bad
    exact (bad (rest j i same)).elim

/-- Without flags, every empty domain has the same interpretation
    of closed unary sentences. No genuinely joint minimal forcing
    set can then exist. -/
theorem unique_empty (empty : I → E → Prop) (live : I → H → Prop)
    (necessary : Minimal empty live) [DecidableEq I] [Subsingleton E] :
    ∀ i j : I, i = j := by
  intro i j
  obtain ⟨x,hi⟩ := necessary.2 i
  obtain ⟨y,hj⟩ := necessary.2 j
  by_cases same : i = j
  · exact same
  · have bad := private_failure empty live necessary i x hi
    rw [Subsingleton.elim x y] at bad
    exact (bad (hj i same)).elim

/-- A constructive finite family of deletion witnesses. -/
private theorem finite_pick {n : Nat} (P : Fin n → E → Prop)
    (h : ∀ i, ∃ x, P i x) : ∃ w : Fin n → E, ∀ i, P i (w i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := h 0
    obtain ⟨g,hg⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    exact ⟨Fin.cases x g, Fin.cases hx hg⟩

/-- Pigeonhole argument via deleting the image of 0. -/
private theorem count {n m : Nat} (f : Fin n → Fin m)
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

theorem bound {n m : Nat} (empty : Fin n → Fin m → Prop)
    (live : Fin n → H → Prop) (minimal : Minimal empty live) : n ≤ m := by
  obtain ⟨w, rest⟩ := finite_pick (fun i x => ∀ j, j ≠ i → empty j x) minimal.2
  exact count w (distinct_deletions empty live minimal w rest)

/-- Each empty interpretation x is excluded by premise x alone.
    With f nullary flags use m = 2^f and (flags = i → ∃x, True). -/
theorem attained (m : Nat) :
    Minimal (fun i x : Fin m => i ≠ x) (fun (_ : Fin m) (_ : Unit) => True) :=
  ⟨⟨⟨(),fun _ => trivial⟩,fun ⟨x,h⟩ => h x rfl⟩, fun i => ⟨i, fun _ ne => ne⟩⟩

end ExistenceSupport
