import Std

/- Keep the logic fixed. Range over complete classical truth theories with
   countably many independent sentences. No assumption of computability is
   needed for the list obstruction. The finite change is effective. -/
namespace Diagonal

inductive Formula where
  | var (index : Nat)
  | neg (p : Formula)
  | both (p q : Formula)

abbrev Assignment := Nat → Bool

def eval (v : Assignment) : Formula → Bool
  | .var i => v i
  | .neg p => !(eval v p)
  | .both p q => eval v p && eval v q

theorem decides (v : Assignment) (p : Formula) :
    (eval v p = true ∧ eval v (.neg p) = false) ∨
    (eval v p = false ∧ eval v (.neg p) = true) := by
  rw [eval]
  cases eval v p <;> decide

def bound : Formula → Nat
  | .var i => i + 1
  | .neg p => bound p
  | .both p q => max (bound p) (bound q)

theorem locality (v w : Assignment) (p : Formula)
    (agree : ∀ i, i < bound p → v i = w i) : eval v p = eval w p := by
  induction p with
  | var i => exact agree i (Nat.lt_succ_self i)
  | neg p ih => rw [eval, eval, ih agree]
  | both p q left right =>
    simp only [bound] at agree
    rw [eval, eval, left (fun i hi => agree i (by omega)),
      right (fun i hi => agree i (by omega))]

def fresh : List Formula → Nat
  | [] => 0
  | p :: ps => max (bound p) (fresh ps)

theorem upper (ps : List Formula) (p : Formula) (h : p ∈ ps) :
    bound p ≤ fresh ps := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rw [fresh]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem indistinguishable (v : Assignment) (ps : List Formula) :
    ∃ w : Assignment, (∀ p ∈ ps, eval v p = eval w p) ∧
        eval v (.var (fresh ps)) ≠ eval w (.var (fresh ps)) := by
  refine ⟨fun i => if i = fresh ps then !v i else v i, ?_, ?_⟩
  · intro p hp
    apply locality
    intro i hi
    exact (if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (upper ps p hp)))).symm
  · simp [eval]

-- Even a catalogue containing arbitrary, possibly invalid answer rows
-- fails at its own index on one consistent, complete theory.
theorem outside_every_catalogue (rows : Nat → Formula → Bool) :
    ∃ v : Assignment, ∀ i, eval v (.var i) ≠ rows i (.var i) := by
  refine ⟨fun i => !(rows i (.var i)), ?_⟩
  intro i
  simp [eval]

end Diagonal

/- Extend any interpreted language by two sentence names for a fresh
   statement and its opposite. Every old valuation gets the same new
   answer within one extension. The old vocabulary may already be infinite. -/
namespace ConservativeExtension

universe u v
variable {F : Type u} {V : Type v}

def follows (sat : V → F → Prop) (X : F → Prop) (p : F) :=
  ∀ a, (∀ x, X x → sat a x) → sat a p

def lift (X : F → Prop) : Sum F Bool → Prop
  | .inl p => X p
  | .inr _ => False

def extend (sat : V → F → Prop) (bit : Bool) (a : V) : Sum F Bool → Prop
  | .inl p => sat a p
  | .inr b => b = bit

theorem conservative (sat : V → F → Prop) (bit : Bool) (X : F → Prop) (p : F) :
    follows (extend sat bit) (lift X) (.inl p) ↔ follows sat X p := by
  constructor
  · intro h a hx
    apply h a
    intro y hy
    cases y with
    | inl q => exact hx q hy
    | inr _ => exact False.elim hy
  · intro h a hx
    exact h a (fun q hq => hx (.inl q) hq)

theorem incompatible (sat : V → F → Prop) (a : V) (b : Bool) :
    follows (extend sat b) (fun _ => False) (.inr b) ∧
    ¬ follows (extend sat (!b)) (fun _ => False) (.inr b) := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  have eq : b = !b := h a (fun _ h' => False.elim h')
  cases b <;> contradiction

-- A decision based on the entire old consequence relation is the
-- same bit for both extensions. One of the two defeats that decision.
theorem no_recovery (sat : V → F → Prop) (a : V)
    (predict : ((F → Prop) → F → Prop) → Bool) :
    ∃ b : Bool, (∀ X p, follows (extend sat b) (lift X) (.inl p) ↔ follows sat X p) ∧
      ¬ follows (extend sat b) (fun _ => False) (.inr (predict (follows sat))) :=
  ⟨_, conservative sat _, (incompatible sat a (predict (follows sat))).2⟩

end ConservativeExtension
