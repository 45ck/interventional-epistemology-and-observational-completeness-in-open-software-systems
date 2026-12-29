import Std

/- Programs execute from left to right. Each semantic table maps the full
   initial state to the full final state. An observer can choose a goal
   after synthesis. It must depend only on this transformation. -/
namespace Synthesis

section General
variable {S A : Type} (op : A → S → S)

def extend (f : S → S) (a : A) : S → S := op a ∘ f

def sem (w : List A) : S → S := w.foldl (extend op) id

theorem append_one (w : List A) (a : A) :
    sem op (w ++ [a]) = extend op (sem op w) a := by
  simp [sem, List.foldl_append]

-- Full semantic equality is stable under every allowed future program.
theorem continuation (p q : List A) (eq : sem op p = sem op q) (u : List A) :
    sem op (p ++ u) = sem op (q ++ u) := by
  unfold sem at *
  rw [List.foldl_append, List.foldl_append, eq]

def Closed (table : (S → S) → Prop) : Prop :=
  table id ∧ ∀ f, table f → ∀ a, table (extend op f a)

def Realised (table : (S → S) → Prop) : Prop :=
  ∀ f, table f → ∃ w, sem op w = f

-- A certificate needs both a witness for every listed transformation and
-- a successor in the table for every primitive at each listed entry.
theorem exact_iff (table : (S → S) → Prop) :
    (Realised op table ∧ Closed op table) ↔
      (∀ f, table f ↔ ∃ w, sem op w = f) := by
  constructor
  · rintro ⟨sound, root, step⟩ f
    refine ⟨sound f, ?_⟩
    rintro ⟨w,rfl⟩
    have aux (p : List A) (g : S → S) (h : table g) :
        table (p.foldl (extend op) g) := by
      induction p generalizing g with
      | nil => exact h
      | cons a u ih => exact ih _ (step _ h a)
    exact aux w id root
  · intro exactness
    refine ⟨fun f => (exactness f).mp, (exactness id).mpr ⟨[],rfl⟩, ?_⟩
    intro f hf a
    obtain ⟨w,rfl⟩ := (exactness f).mp hf
    exact (exactness _).mpr ⟨w ++ [a],append_one op w a⟩

-- The cumulative breadth-first layers keep every earlier transformation.
def layer : Nat → (S → S) → Prop
  | 0, f => f = id
  | n+1, f => layer n f ∨ ∃ g a, layer n g ∧ extend op g a = f

theorem layer_iff (n : Nat) (f : S → S) :
    layer op n f ↔ ∃ w, w.length ≤ n ∧ sem op w = f := by
  induction n generalizing f with
  | zero =>
    constructor
    · intro eq
      exact ⟨[], Nat.le_refl 0, Eq.symm (show f = id from eq)⟩
    · rintro ⟨w,hw,rfl⟩
      cases w with
      | nil => rfl
      | cons a w => simp at hw
  | succ n ih =>
    rw [layer]
    constructor
    · rintro (old | ⟨g,a,hg,rfl⟩)
      · obtain ⟨w,hw,e⟩ := (ih f).mp old
        exact ⟨w, Nat.le.step hw, e⟩
      · obtain ⟨w,hw,rfl⟩ := (ih g).mp hg
        exact ⟨w ++ [a], by simpa using Nat.succ_le_succ hw, append_one op w a⟩
    · rintro ⟨w,hw,rfl⟩
      by_cases empty : w = []
      · subst w
        exact Or.inl ((ih _).mpr ⟨[], Nat.zero_le _, rfl⟩)
      · refine Or.inr ⟨sem op w.dropLast, w.getLast empty,
            (ih _).mpr ⟨w.dropLast, by rw [List.length_dropLast]; omega, rfl⟩, ?_⟩
        rw [← append_one, List.dropLast_concat_getLast]

theorem first_hit (goal : (S → S) → Prop) (n : Nat)
    (hit : ∃ f, layer op (n+1) f ∧ goal f)
    (absent : ¬ ∃ f, layer op n f ∧ goal f) :
    ∃ w, w.length = n+1 ∧ goal (sem op w) ∧
      ∀ u, goal (sem op u) → w.length ≤ u.length := by
  obtain ⟨f,h,g⟩ := hit
  obtain ⟨w,len,rfl⟩ := (layer_iff op _ f).mp h
  have lower (u : List A) (hu : goal (sem op u)) : n < u.length := by
    apply Nat.lt_of_not_ge
    intro small
    exact absent ⟨_, (layer_iff op _ _).mpr ⟨u,small,rfl⟩, hu⟩
  have := lower w g
  exact ⟨w, by omega, g, fun u hu => Nat.le_trans len (lower u hu)⟩

theorem fixed_point (n : Nat) (stable : ∀ f, layer op (n+1) f → layer op n f) :
    ∀ f, layer op n f ↔ ∃ w, sem op w = f := by
  apply (exact_iff op _).mp
  refine ⟨?_, (layer_iff op _ _).mpr ⟨[], Nat.zero_le _, rfl⟩, ?_⟩
  · intro f h
    obtain ⟨w,_,eq⟩ := (layer_iff op n f).mp h
    exact ⟨w,eq⟩
  · intro f h a
    exact stable _ (Or.inr ⟨f,a,h,rfl⟩)

end General


-- The only meter coupling is R. A, B and C act on the three system bits.
-- All writes are reversible XOR operations. No intermediate feedback.
namespace Wires

structure State where
  m : Bool
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq

inductive Gate where
  | R | A | B | C

open Gate

def gate : Gate → State → State
  | .R, s => {s with m := s.m ^^ s.x}
  | .A, s => {s with x := s.x ^^ s.y}
  | .B, s => {s with y := s.y ^^ s.z}
  | .C, s => {s with z := s.z ^^ true}

-- Ten coefficients above the diagonal in the order (m,x,y,z,1).
-- The constant wire is always true.
structure Coeff where
  mx : Bool
  my : Bool
  mz : Bool
  mb : Bool
  xy : Bool
  xz : Bool
  xk : Bool
  yz : Bool
  yk : Bool
  zk : Bool

def render (c : Coeff) (s : State) : State :=
  ⟨s.m ^^ (c.mx && s.x) ^^ (c.my && s.y) ^^ (c.mz && s.z) ^^ c.mb,
   s.x ^^ (c.xy && s.y) ^^ (c.xz && s.z) ^^ c.xk,
   s.y ^^ (c.yz && s.z) ^^ c.yk,
   s.z ^^ c.zk⟩

def next (c : Coeff) : Gate → Coeff
  | .R => {c with mx := c.mx ^^ true, my := c.my ^^ c.xy,
                  mz := c.mz ^^ c.xz, mb := c.mb ^^ c.xk}
  | .A => {c with xy := c.xy ^^ true, xz := c.xz ^^ c.yz, xk := c.xk ^^ c.yk}
  | .B => {c with yz := c.yz ^^ true, yk := c.yk ^^ c.zk}
  | .C => {c with zk := c.zk ^^ true}

def zero : Coeff := ⟨false,false,false,false,false,false,false,false,false,false⟩

theorem render_zero : render zero = id := by
  funext s
  simp [render, zero]

theorem render_step (c : Coeff) (a : Gate) :
    render (next c a) = extend gate (render c) a := by
  funext s
  cases a <;>
    simp only [next, render, extend, Function.comp_apply, gate,
      Bool.and_xor_distrib_right, Bool.true_and,
      Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem triangular (w : List Gate) :
    render (w.foldl next zero) = sem gate w := by
  have aux (p : List Gate) (c : Coeff) :
      render (p.foldl next c) = p.foldl (extend gate) (render c) := by
    induction p generalizing c with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.foldl_cons, ih, render_step]
  rw [aux, render_zero]
  rfl

-- The all-zero state and three single-bit system inputs distinguish
-- all different coefficient encodings. Ten independent Boolean slots
-- bound the number of fixed-word transformations by 2^10.
theorem unique (c d : Coeff) (same : render c = render d) : c = d := by
  cases c
  cases d
  have k := congrFun same ⟨false,false,false,false⟩
  have x := congrFun same ⟨false,true,false,false⟩
  have y := congrFun same ⟨false,false,true,false⟩
  have z := congrFun same ⟨false,false,false,true⟩
  simp only [render, Bool.and_false, Bool.and_true, Bool.false_xor,
    Bool.xor_false, State.mk.injEq] at k x y z
  rw [k.1, k.2.1, k.2.2.1, k.2.2.2] at x y z
  simp only [Bool.xor_left_inj] at x y z
  simp only [k.1, k.2.1, k.2.2.1, k.2.2.2, x.1, y.1, y.2.1,
    z.1, z.2.1, z.2.2.1]

-- An AND detector cannot even get the right reading with m=x=false.
-- This remains impossible if disturbance of x,y,z at exit is permitted.
theorem no_and (w : List Gate) :
    ¬ ∀ y z : Bool, (sem gate w ⟨false,false,y,z⟩).m = (y && z) := by
  rw [← triangular]
  generalize w.foldl next zero = c
  have impossible : ∀ a b d : Bool,
      ¬ ∀ y z : Bool, ((a && y) ^^ (b && z) ^^ d) = (y && z) := by decide
  intro correct
  apply impossible c.my c.mz c.mb
  intro y z
  simpa [render] using correct y z

-- These witnesses are checked against every initial state, including
-- both initial meter values. The meter can be reused without a reset.
theorem measure_z :
    ∀ m x y z : Bool,
      sem gate [R,A,B,A,R,A,B,A] ⟨m,x,y,z⟩ =
        ⟨m ^^ z,x,y,z⟩ := by decide

theorem flip_x :
    ∀ m x y z : Bool,
      sem gate [A,B,C,B,A,B,C,B] ⟨m,x,y,z⟩ =
        ⟨m,x ^^ true,y,z⟩ := by decide

-- Ten independent conditional writes. Each macro restores all wires
-- except the destination. Execute in meter, x, y, z order so later
-- writes never change a source before an earlier write uses it.
def pick (b : Bool) (w : List Gate) : List Gate := if b then w else []

def build (c : Coeff) : List Gate :=
  pick c.mx [R] ++
  pick c.my [R,A,R,A] ++
  pick c.mz [R,A,B,A,R,A,B,A] ++
  pick c.mb [R,A,B,C,B,A,B,C,B,R,A,B,C,B,A,B,C,B] ++
  pick c.xy [A] ++
  pick c.xz [A,B,A,B] ++
  pick c.xk [A,B,C,B,A,B,C,B] ++
  pick c.yz [B] ++
  pick c.yk [B,C,B,C] ++
  pick c.zk [C]

theorem sequence_apply (p q : List Gate) (s : State) :
    sem gate (p ++ q) s = sem gate q (sem gate p s) := by
  have run (u : List Gate) (f : State → State) (v : State) :
      u.foldl (extend gate) f v = u.foldl (fun t a => gate a t) (f v) := by
    induction u generalizing f with
    | nil => rfl
    | cons a tail ih => exact ih (extend gate f a)
  unfold sem
  rw [List.foldl_append, run q, run q id]
  rfl

theorem construct (c : Coeff) : sem gate (build c) = render c := by
  have mx : ∀ b m x y z : Bool, sem gate (pick b [R]) ⟨m,x,y,z⟩ =
      ⟨m ^^ (b && x),x,y,z⟩ := by decide
  have my : ∀ b m x y z : Bool, sem gate (pick b [R,A,R,A]) ⟨m,x,y,z⟩ =
      ⟨m ^^ (b && y),x,y,z⟩ := by decide
  have mz : ∀ b m x y z : Bool, sem gate (pick b [R,A,B,A,R,A,B,A]) ⟨m,x,y,z⟩ =
      ⟨m ^^ (b && z),x,y,z⟩ := by decide
  have mb : ∀ b m x y z : Bool,
      sem gate (pick b [R,A,B,C,B,A,B,C,B,R,A,B,C,B,A,B,C,B]) ⟨m,x,y,z⟩ =
      ⟨m ^^ b,x,y,z⟩ := by decide
  have xy : ∀ b m x y z : Bool, sem gate (pick b [A]) ⟨m,x,y,z⟩ =
      ⟨m,x ^^ (b && y),y,z⟩ := by decide
  have xz : ∀ b m x y z : Bool, sem gate (pick b [A,B,A,B]) ⟨m,x,y,z⟩ =
      ⟨m,x ^^ (b && z),y,z⟩ := by decide
  have xk : ∀ b m x y z : Bool, sem gate (pick b [A,B,C,B,A,B,C,B]) ⟨m,x,y,z⟩ =
      ⟨m,x ^^ b,y,z⟩ := by decide
  have yz : ∀ b m x y z : Bool, sem gate (pick b [B]) ⟨m,x,y,z⟩ =
      ⟨m,x,y ^^ (b && z),z⟩ := by decide
  have yk : ∀ b m x y z : Bool, sem gate (pick b [B,C,B,C]) ⟨m,x,y,z⟩ =
      ⟨m,x,y ^^ b,z⟩ := by decide
  have zk : ∀ b m x y z : Bool, sem gate (pick b [C]) ⟨m,x,y,z⟩ =
      ⟨m,x,y,z ^^ b⟩ := by decide
  funext s
  cases s
  simp only [build, sequence_apply, mx, my, mz, mb, xy, xz, xk, yz, yk, zk]
  rfl

-- Each realizable fixed-word transformation corresponds to a unique
-- ten-bit encoding. Conversely build realizes every encoding.
theorem characterisation (f : State → State) :
    (∃ w, sem gate w = f) ↔ ∃ c, render c = f ∧ ∀ d, render d = f → d = c := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, triangular w, fun d hd => unique _ _ (hd.trans (triangular w).symm)⟩
  · rintro ⟨c,rfl,_⟩
    exact ⟨build c,construct c⟩

end Wires

end Synthesis
