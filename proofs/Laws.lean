import Std

/- Lattice laws with integer outputs. A degree bound is a statement about
   mixed differences on the *entire* lattice. It cannot be validated by
   testing only the finite triangle used for identification. -/
namespace Laws

abbrev Response := Int → Int → Int

def dx (f : Response) (x v : Int) := f (x + 1) v - f x v
def dv (f : Response) (x v : Int) := f x (v + 1) - f x v

-- All mixed differences of total order d+1 must be zero.
def Order : Nat → Response → Prop
  | 0, f => ∀ x v, dx f x v = 0 ∧ dv f x v = 0
  | d+1, f => Order d (dx f) ∧ Order d (dv f)

def Triangle (d : Nat) (f g : Response) :=
  ∀ x v : Int, 0 ≤ x → 0 ≤ v → x + v ≤ (d : Int) → f x v = g x v

-- Propagation works both ways because the inputs are integers.
theorem along_axis (p : Int → Prop) (base : p 0)
    (step : ∀ i, p i ↔ p (i + 1)) (i : Int) : p i := by
  have aux (n : Nat) (k : Int) (small : k.natAbs ≤ n) : p k := by
    induction n generalizing k with
    | zero =>
      have h : k = 0 := by omega
      exact h.symm ▸ base
    | succ n ih =>
      by_cases pos : 0 < k
      · have h := (step (k - 1)).mp (ih (k - 1) (by omega))
        rwa [Int.sub_add_cancel] at h
      · by_cases z : k = 0
        · exact z.symm ▸ base
        · exact (step k).mpr (ih (k + 1) (by omega))
  exact aux i.natAbs i (by omega)

theorem from_differences {f g : Response} (start : f 0 0 = g 0 0)
    (hx : ∀ x v, dx f x v = dx g x v)
    (hv : ∀ x v, dv f x v = dv g x v) : f = g := by
  have axis (x : Int) : f x 0 = g x 0 := by
    refine along_axis (fun i => f i 0 = g i 0) start ?_ x
    intro i
    have h := hx i 0
    unfold dx at h
    change f i 0 = g i 0 ↔ f (i+1) 0 = g (i+1) 0
    omega
  funext x v
  refine along_axis (fun j => f x j = g x j) (axis x) ?_ v
  intro j
  have h := hv x j
  unfold dv at h
  change f x j = g x j ↔ f x (j+1) = g x (j+1)
  omega

-- No hypothesis about a particular choice of polynomial coefficients is
-- used. The bound and exact agreement on the triangle suffice.
theorem identify {d : Nat} {f g : Response}
    (hf : Order d f) (hg : Order d g) (same : Triangle d f g) : f = g := by
  induction d generalizing f g with
  | zero =>
    apply from_differences (same 0 0 (by decide) (by decide) (by decide))
    · intro x v
      exact ((hf x v).1).trans (hg x v).1.symm
    · intro x v
      exact ((hf x v).2).trans (hg x v).2.symm
  | succ d ih =>
    rw [Order] at hf hg
    apply from_differences (same 0 0 (by decide) (by decide) (by omega))
    · have h : Triangle d (dx f) (dx g) := by
        intro x v nx nv cap
        unfold dx
        rw [same (x+1) v (by omega) nv (by omega), same x v nx nv (by omega)]
      exact fun x v => congrFun (congrFun (ih hf.1 hg.1 h) x) v
    · have h : Triangle d (dv f) (dv g) := by
        intro x v nx nv cap
        unfold dv
        rw [same x (v+1) nx (by omega) (by omega), same x v nx nv (by omega)]
      exact fun x v => congrFun (congrFun (ih hf.2 hg.2 h) x) v


-- Elementary rules for showing that a proposed response has finite order.
theorem constant_order (d : Nat) (c : Int) : Order d (fun _ _ => c) := by
  induction d generalizing c with
  | zero => simp [Order, dx, dv]
  | succ d ih =>
    rw [Order]
    exact ⟨ih (c-c), ih (c-c)⟩

theorem add_order {d : Nat} {f g : Response} (hf : Order d f) (hg : Order d g) :
    Order d (fun x v => f x v + g x v) := by
  induction d generalizing f g with
  | zero =>
    intro x v
    have a := hf x v
    have b := hg x v
    simp only [dx,dv] at a b ⊢
    constructor <;> omega
  | succ d ih =>
    rw [Order] at hf hg ⊢
    have a : dx (fun x v => f x v + g x v) = (fun x v => dx f x v + dx g x v) := by
      funext x v; simp only [dx]; omega
    have b : dv (fun x v => f x v + g x v) = (fun x v => dv f x v + dv g x v) := by
      funext x v; simp only [dv]; omega
    rw [a,b]
    exact ⟨ih hf.1 hg.1, ih hf.2 hg.2⟩

theorem shift_order {d : Nat} {f : Response} (h : Order d f) (c : Int) :
    Order (d+1) (fun x v => f x v * (x+c)) := by
  induction d generalizing f c with
  | zero =>
    have a : dx (fun x v => f x v * (x+c)) = f := by
      funext x v
      have eq : f (x+1) v = f x v := by
        have t := (h x v).1
        unfold dx at t; omega
      simp only [dx]; rw [eq]
      simp only [Int.mul_add, Int.mul_one]; omega
    have b : dv (fun x v => f x v * (x+c)) = (fun _ _ => 0) := by
      funext x v
      have eq : f x (v+1) = f x v := by
        have t := (h x v).2
        unfold dv at t; omega
      simp only [dv]; rw [eq]; omega
    rw [Order,a,b]
    exact ⟨h,constant_order _ _⟩
  | succ d ih =>
    have a : dx (fun x v => f x v * (x+c)) =
        (fun x v => dx f x v * (x+(1+c)) + f x v) := by
      funext x v; simp only [dx]
      simp only [Int.sub_mul, Int.mul_add, Int.mul_one]; omega
    have b : dv (fun x v => f x v * (x+c)) = (fun x v => dv f x v * (x+c)) := by
      funext x v; simp only [dv]; rw [Int.sub_mul]
    rw [Order,a,b]
    exact ⟨add_order (ih h.1 (1+c)) h, ih h.2 c⟩

theorem mul_x {d : Nat} {f : Response} (h : Order d f) :
    Order (d+1) (fun x v => f x v * x) := by
  simpa using shift_order h 0

theorem swap_order {d : Nat} {f : Response} (h : Order d f) :
    Order d (fun x v => f v x) := by
  induction d generalizing f with
  | zero => exact fun x v => ⟨(h v x).2,(h v x).1⟩
  | succ d ih => exact ⟨ih h.2, ih h.1⟩

theorem mul_v {d : Nat} {f : Response} (h : Order d f) :
    Order (d+1) (fun x v => f x v * v) :=
  swap_order (mul_x (swap_order h))

-- A synthetic force law from two first differences of position.
def acceleration (x v : Int) := -2*x - 3*v - x*x*x - 2*x*x*v

theorem order_three : Order 3 acceleration := by
  have u := add_order (mul_x (constant_order 2 (-2))) (mul_v (constant_order 2 (-3)))
  have a := mul_x (mul_x (mul_x (constant_order 0 (-1))))
  have b := mul_v (mul_x (mul_x (constant_order 0 (-2))))
  have agree : acceleration =
      (fun x v => -2*x + (-3)*v + ((-1)*x*x*x + (-2)*x*x*v)) := by
    funext x v
    simp only [acceleration, Int.neg_mul, Int.one_mul]
    omega
  rw [agree]
  exact add_order u (add_order a b)

theorem not_quadratic : ¬ Order 2 acceleration := by
  intro h
  have hz : dx (dx (dx acceleration)) 0 0 = 0 := (h.1.1 0 0).1
  exact (by decide : dx (dx (dx acceleration)) 0 0 ≠ 0) hz

-- Every point on either axis misses this interaction. A single mixed
-- trial separates the two laws, even though both meet the order bound.
def separate (x v : Int) := -2*x - 3*v - x*x*x

theorem mixed_probe :
    Order 3 separate ∧
    (∀ x v, x = 0 ∨ v = 0 → separate x v = acceleration x v) ∧
    separate 1 1 ≠ acceleration 1 1 := by
  constructor
  · have u := add_order (mul_x (constant_order 2 (-2))) (mul_v (constant_order 2 (-3)))
    have a := mul_x (mul_x (mul_x (constant_order 0 (-1))))
    have agree : separate =
        (fun x v => -2*x + (-3)*v + (-1)*x*x*x) := by
      funext x v
      simp only [separate, Int.neg_mul, Int.one_mul]
      omega
    rw [agree]
    exact add_order u a
  · constructor
    · intro x v axis
      rcases axis with rfl | rfl <;> simp [separate,acceleration]
    · decide


-- Sharpness for the stated measurement design. To distinguish a
-- selected point, use a product in its three barycentric coordinates.
theorem neg_order {d : Nat} {f : Response} (h : Order d f) :
    Order d (fun x v => -f x v) := by
  induction d generalizing f with
  | zero =>
    intro x v
    have a := h x v
    simp only [dx,dv] at a ⊢
    constructor <;> omega
  | succ d ih =>
    have a : dx (fun x v => -f x v) = (fun x v => -dx f x v) := by
      funext x v; simp only [dx]; omega
    have b : dv (fun x v => -f x v) = (fun x v => -dv f x v) := by
      funext x v; simp only [dv]; omega
    rw [Order,a,b]
    exact ⟨ih h.1,ih h.2⟩

def fall (u : Int) : Nat → Int
  | 0 => 1
  | n+1 => fall u n * (u - (n : Int))

theorem fall_zero {k : Nat} {u : Int} (hu : 0 ≤ u) (small : u < (k : Int)) :
    fall u k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fall]
    by_cases lt : u < (k : Int)
    · rw [ih lt, Int.zero_mul]
    · have eq : u - (k : Int) = 0 := by omega
      rw [eq, Int.mul_zero]

theorem fall_pos {k : Nat} {u : Int} (large : (k : Int) ≤ u) :
    0 < fall u k := by
  induction k with
  | zero => exact Int.zero_lt_one
  | succ k ih =>
    rw [fall]
    exact Int.mul_pos (ih (by omega)) (by omega)

theorem fall_order {n : Nat} {f : Response} (h : Order n f) (k : Nat) (u : Response)
    (step : ∀ (m : Nat) (g : Response), Order m g → ∀ c : Int,
        Order (m+1) (fun x v => g x v * (u x v - c))) :
    Order (n+k) (fun x v => f x v * fall (u x v) k) := by
  induction k with
  | zero => simpa [fall]
  | succ k ih =>
    simpa only [fall, Int.mul_assoc] using step _ _ ih (k : Int)

def spike (d a b : Nat) (x v : Int) :=
  fall x a * fall v b * fall ((d : Int) - x - v) (d - a - b)

theorem spike_order (d a b : Nat) (inside : a+b ≤ d) : Order d (spike d a b) := by
  have first : Order a (fun x _ => fall x a) := by
    have p := fall_order (constant_order 0 1) a (fun x _ => x)
      (fun _ _ h c => by simpa only [Int.sub_eq_add_neg] using shift_order h (-c))
    simpa using p
  have second := fall_order first b (fun _ v => v)
    (fun _ _ h c => by simpa only [Int.sub_eq_add_neg] using swap_order (shift_order (swap_order h) (-c)))
  have final := fall_order second (d-a-b) (fun x v => (d : Int) - x - v) (by
    intro m g h c
    have eq : (fun x v => g x v * ((d : Int) - x - v - c)) =
        (fun x v => -(g x v * (x + (c - d)) + g x v * v)) := by
      funext x v; simp only [Int.mul_sub,Int.mul_add]; omega
    rw [eq]
    exact neg_order (add_order (shift_order h (c - d)) (mul_v h)))
  rw [show a+b+(d-a-b) = d by omega] at final
  exact final

-- No single sample can be omitted from this triangle. This statement
-- concerns this design and does not compare it with arbitrary queries.
theorem indispensable {d a b : Nat} (inside : a+b ≤ d) (f : Response) (h : Order d f) :
    ∃ g : Response, Order d g ∧ f a b ≠ g a b ∧
      ∀ x v : Int, 0 ≤ x → 0 ≤ v → x+v ≤ (d : Int) →
      (x ≠ (a : Int) ∨ v ≠ (b : Int)) → f x v = g x v := by
  refine ⟨fun x v => f x v + spike d a b x v, add_order h (spike_order d a b inside), ?_, ?_⟩
  · have positive : 0 < spike d a b a b := by
      unfold spike
      exact Int.mul_pos (Int.mul_pos (fall_pos (by omega)) (fall_pos (by omega))) (fall_pos (by omega))
    change f a b ≠ f a b + spike d a b a b
    omega
  · intro x v nx nv cap apart
    have vanishes : spike d a b x v = 0 := by
      unfold spike
      by_cases xa : x < (a : Int)
      · simp [fall_zero nx xa]
      by_cases vb : v < (b : Int)
      · simp [fall_zero nv vb]
      have z : fall ((d : Int) - x - v) (d-a-b) = 0 := fall_zero (by omega) (by omega)
      simp [z]
    simp [vanishes]

end Laws

/- Adaptive identification by exact point values. No restriction is made on
   where the next question is asked or how it depends on previous answers.
   A rank witness consists of distinct anchors with one permitted response
   per anchor. Each response is nonzero there and zero at all other anchors.
   No division is needed, even when these values are not units in Int. -/
namespace ExperimentBound
variable {P D : Type}

def Linear (law : (P → Int) → Prop) :=
  ∀ f g, law f → law g → ∀ a b : Int, law (fun p => a * f p + b * g p)

structure Diagonal (law : (P → Int) → Prop) (sites : List P)
    (basis : P → P → Int) : Prop where
  distinct : sites.Nodup
  valid : ∀ i ∈ sites, law (basis i)
  nonzero : ∀ i ∈ sites, basis i i ≠ 0
  off : ∀ i ∈ sites, ∀ j ∈ sites, i ≠ j → basis i j = 0

variable {law : (P → Int) → Prop} {sites : List P} {basis : P → P → Int}

-- Enforcing zero at one more site removes at most one direction.
-- It does not spoil any simultaneous zeros that the family already has.
theorem eliminate (linear : Linear law) (h : Diagonal law sites basis) (p : P) :
    ∃ (rest : List P) (g : P → P → Int),
      sites.length ≤ rest.length + 1 ∧ Diagonal law rest g ∧
      (∀ i ∈ rest, g i p = 0) ∧
      (∀ q, (∀ i ∈ sites, basis i q = 0) → ∀ i ∈ rest, g i q = 0) := by
  classical
  by_cases visible : ∃ k ∈ sites, basis k p ≠ 0
  · obtain ⟨k,mem,pivot⟩ := visible
    let g (i q : P) := basis k p * basis i q + (-basis i p) * basis k q
    have old {i} (hi : i ∈ sites.erase k) : i ∈ sites := List.mem_of_mem_erase hi
    have away {i} (hi : i ∈ sites.erase k) : basis k i = 0 := by
      apply h.off k mem i (old hi)
      exact fun e => h.distinct.not_mem_erase (e.symm ▸ hi)
    refine ⟨sites.erase k,g,?_,?_,?_,?_⟩
    · rw [List.length_erase_of_mem mem]
      omega
    · constructor
      · exact h.distinct.erase k
      · intro i hi
        exact linear _ _ (h.valid i (old hi)) (h.valid k mem) _ _
      · intro i hi
        simp only [g,away hi,Int.mul_zero,Int.add_zero]
        exact Int.mul_ne_zero pivot (h.nonzero i (old hi))
      · intro i hi j hj ne
        simp [g,away hj,h.off i (old hi) j (old hj) ne]
    · intro i _
      simp only [g,Int.neg_mul,Int.mul_comm (basis i p) (basis k p)]
      omega
    · intro q prev i hi
      simp [g,prev i (old hi),prev k mem]
  · refine ⟨sites,basis,by omega,h,?_,fun _ prev => prev⟩
    intro i hi
    exact Classical.byContradiction (fun ne => visible ⟨i,hi,ne⟩)

theorem invisible (linear : Linear law) (h : Diagonal law sites basis)
    (queries : List P) (short : queries.length < sites.length) :
    ∃ f, law f ∧ (∃ p, f p ≠ 0) ∧ (∀ p ∈ queries, f p = 0) ∧
      ∀ q, (∀ i ∈ sites, basis i q = 0) → f q = 0 := by
  induction queries generalizing sites basis with
  | nil =>
    cases sites with
    | nil => simp at short
    | cons i others =>
      have hi : i ∈ i :: others := by simp
      exact ⟨basis i,h.valid i hi,⟨i,h.nonzero i hi⟩,by simp,fun _ z => z i hi⟩
  | cons p qs ih =>
    obtain ⟨rs,g,bound,hg,current,preserved⟩ := eliminate linear h p
    rw [List.length_cons] at short
    obtain ⟨f,hf,nz,vanish,old⟩ := ih hg (by omega)
    refine ⟨f,hf,nz,?_,fun q z => old q (preserved q z)⟩
    intro q mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst q; exact old p current
    · exact vanish q tail

inductive Policy (P D : Type) where
  | stop (result : D)
  | ask (p : P) (next : Int → Policy P D)

def path (f : P → Int) : Policy P D → List P
  | .stop _ => []
  | .ask p next => p :: path f (next (f p))

def answer (f : P → Int) : Policy P D → D
  | .stop d => d
  | .ask p next => answer f (next (f p))

theorem same_transcript (t : Policy P D) (f g : P → Int)
    (agree : ∀ p ∈ path f t, f p = g p) :
    path f t = path g t ∧ answer f t = answer g t := by
  induction t with
  | stop => exact ⟨rfl,rfl⟩
  | ask p next ih =>
    have now := agree p (by simp [path])
    obtain ⟨a,b⟩ := ih (f p) (fun q mem => agree q (by simp [path,mem]))
    simp only [path,answer,← now,a,b,and_self]

-- The second law depends on the first law's actual path. Determinism
-- makes that path repeat under the alternative, including its stopping rule.
theorem rival (linear : Linear law) (h : Diagonal law sites basis)
    (t : Policy P D) (f : P → Int) (valid : law f)
    (short : (path f t).length < sites.length) :
    ∃ g, law g ∧ f ≠ g ∧ path f t = path g t ∧ answer f t = answer g t := by
  obtain ⟨u,hu,⟨q,nz⟩,zero,_⟩ := invisible linear h (path f t) short
  refine ⟨fun p => f p + u p,?_,?_,?_⟩
  · simpa using linear f u valid hu 1 1
  · intro eq
    have atQ : f q = f q + u q := congrFun eq q
    omega
  · exact same_transcript t _ _ (fun p mem => by simp [zero p mem])

-- Every successful run requires at least as many point measurements
-- as there are anchors. The algorithm need not measure the anchors.
theorem lower_bound (linear : Linear law) (h : Diagonal law sites basis)
    (t : Policy P D)
    (identifies : ∀ f g, law f → law g → answer f t = answer g t → f = g)
    (f : P → Int) (valid : law f) : sites.length ≤ (path f t).length := by
  apply Nat.le_of_not_lt
  intro short
  obtain ⟨g,hg,ne,_,eq⟩ := rival linear h t f valid short
  exact ne (identifies f g valid hg eq)

-- A concrete instance. The class below is the integer linear span of
-- ten explicit polynomials of degree at most three. This subclass alone
-- forces ten probes. Translating it by any fixed response does too.
abbrev Point := Int × Int

def triangle : List Point :=
  [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]

abbrev factor := Laws.fall
def spike (a p : Point) : Int :=
  factor p.1 a.1.toNat * factor p.2 a.2.toNat *
  factor (3 - p.1 - p.2) (3 - a.1 - a.2).toNat

inductive Span : (Point → Int) → Prop where
  | term (a : Point) (mem : a ∈ triangle) : Span (spike a)
  | combine {f g : Point → Int} : Span f → Span g →
      ∀ a b : Int, Span (fun p => a * f p + b * g p)

theorem span_linear : Linear Span :=
  fun _ _ hf hg => .combine hf hg

theorem cubic_anchors : Diagonal Span triangle spike := by
  constructor
  · decide
  · exact Span.term
  · have nz : triangle.all (fun i => decide (spike i i ≠ 0)) = true := by decide
    simpa only [List.all_eq_true,decide_eq_true_eq] using nz
  · have off : triangle.all (fun i => triangle.all (fun j => decide (i ≠ j → spike i j = 0))) = true := by decide
    simpa only [List.all_eq_true,decide_eq_true_eq] using off

-- No assumption of linearity for the full model is needed. Around the
-- particular truth, it suffices to admit these cubic perturbations.
theorem ten_probes (model : (Point → Int) → Prop) (t : Policy Point D)
    (identifies : ∀ f g, model f → model g → answer f t = answer g t → f = g)
    (f : Point → Int) (valid : model f)
    (rich : ∀ u, Span u → model (fun p => f p + u p)) :
    10 ≤ (path f t).length := by
  apply Nat.le_of_not_lt
  intro short
  obtain ⟨u,hu,⟨q,nz⟩,zero,_⟩ := invisible span_linear cubic_anchors (path f t) short
  have eq := same_transcript t f (fun p => f p + u p) (fun p mem => by simp [zero p mem])
  have h : f q = f q + u q := congrFun (identifies _ _ valid (rich u hu) eq.2) q
  omega

theorem span_example (t : Policy Point D)
    (identifies : ∀ f g, Span f → Span g → answer f t = answer g t → f = g)
    (f : Point → Int) (valid : Span f) : 10 ≤ (path f t).length :=
  lower_bound span_linear cubic_anchors t identifies f valid

end ExperimentBound

-- The class in the lower bound is precisely the class in the
-- lattice identification theorem above, with arguments paired.
namespace ExperimentBound

def cubic (f : Point → Int) := Laws.Order 3 (fun x v => f (x,v))

theorem scale {d : Nat} {f : Laws.Response} (hf : Laws.Order d f) (a : Int) :
    Laws.Order d (fun x v => a * f x v) := by
  induction d generalizing f with
  | zero =>
    intro x v
    have h := hf x v
    simp only [Laws.dx, Laws.dv, ← Int.mul_sub] at *
    simp [h.1,h.2]
  | succ d ih =>
    rw [Laws.Order] at hf ⊢
    constructor
    · simpa only [Laws.dx, Int.mul_sub] using ih hf.1
    · simpa only [Laws.dv, Int.mul_sub] using ih hf.2

theorem all_spikes {f : Point → Int} (h : Span f) : cubic f := by
  induction h with
  | term a mem =>
    have inside : ∀ p ∈ triangle, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 3 := by
      simp only [triangle, List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const,and_true]
      decide
    have props := inside a mem
    have e : (fun x v => spike a (x,v)) = Laws.spike 3 a.1.toNat a.2.toNat := by
      funext x v
      simp only [spike,Laws.spike]
      rw [show ((3:Int) - a.1 - a.2).toNat = 3 - a.1.toNat - a.2.toNat by omega]
      rfl
    unfold cubic
    rw [e]
    apply Laws.spike_order
    omega
  | combine _ _ a b ih jh =>
    unfold cubic at *
    exact Laws.add_order (scale ih a) (scale jh b)

theorem ten_necessary {D : Type} (t : Policy Point D)
    (identifies : ∀ f g, cubic f → cubic g → answer f t = answer g t → f = g)
    (f : Point → Int) (valid : cubic f) : 10 ≤ (path f t).length := by
  apply ten_probes cubic t identifies f valid
  intro g h
  exact Laws.add_order valid (all_spikes h)

theorem ten_sufficient (f g : Point → Int) (hf : cubic f) (hg : cubic g)
    (data : ∀ p ∈ triangle, f p = g p) : f = g := by
  have h := Laws.identify hf hg (by
    intro x v nx nv cap
    apply data (x,v)
    simp only [triangle, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    omega)
  funext p
  exact congrFun (congrFun h p.1) p.2
end ExperimentBound

namespace Laws

-- Independent constructive learner. At stage n, integrate the
-- recursively estimated differences first along x, then along v.
-- Its input is an oracle. The locality theorem bounds what it can use.
def segment (delta : Int → Int) (start : Int) : Nat → Int
  | 0 => 0
  | n+1 => segment delta start n + delta (start + n)

def integral (delta : Int → Int) (stop : Int) : Int :=
  if stop ≥ 0 then segment delta 0 stop.toNat
  else -(segment delta stop (-stop).toNat)

theorem segment_diff (f : Int → Int) (a : Int) (n : Nat) :
    segment (fun i => f (i+1) - f i) a n = f (a+n) - f a := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment, ih, show a + ((n+1 : Nat) : Int) = a + n + 1 by omega]
    omega

theorem telescope (f : Int → Int) (b : Int) :
    integral (fun i => f (i+1) - f i) b = f b - f 0 := by
  unfold integral
  split
  · rw [segment_diff, show (0:Int) + b.toNat = b by omega]
  · rw [segment_diff, show b + (-b).toNat = 0 by omega]
    omega

def estimate : Nat → Response → Response
  | 0, f => fun _ _ => f 0 0
  | n+1, f => fun x v =>
      f 0 0 + integral (fun i => estimate n (dx f) i 0) x
            + integral (fun i => estimate n (dv f) x i) v

theorem local_data {n : Nat} {f g : Response} (data : Triangle n f g) :
    estimate n f = estimate n g := by
  have origin := data 0 0 (by decide) (by decide) (by omega)
  induction n generalizing f g with
  | zero => simp [estimate, origin]
  | succ n ih =>
    have hx : Triangle n (dx f) (dx g) := by
      intro x v nx nv cap
      unfold dx
      rw [data (x+1) v (by omega) nv (by omega), data x v nx nv (by omega)]
    have hv : Triangle n (dv f) (dv g) := by
      intro x v nx nv cap
      unfold dv
      rw [data x (v+1) nx (by omega) (by omega), data x v nx nv (by omega)]
    simp only [estimate, origin, ih hx (hx 0 0 (by decide) (by decide) (by omega)),
      ih hv (hv 0 0 (by decide) (by decide) (by omega))]

theorem estimate_exact {n : Nat} {f : Response} (h : Order n f) :
    estimate n f = f := by
  induction n generalizing f with
  | zero =>
    rw [estimate]
    apply identify (constant_order 0 (f 0 0)) h
    intro x v nx nv cap
    rw [show x = 0 by omega, show v = 0 by omega]
  | succ n ih =>
    rw [Order] at h
    funext x v
    rw [estimate, ih h.1, ih h.2]
    unfold dx dv
    have hx := telescope (fun i => f i 0) x
    have hv := telescope (fun i => f x i) v
    simp only [hx, hv]
    omega

theorem raise_order {n : Nat} {f : Response} (h : Order n f) : Order (n+1) f := by
  induction n generalizing f with
  | zero =>
    have a : dx f = (fun _ _ => 0) := by funext x v; exact (h x v).1
    have b : dv f = (fun _ _ => 0) := by funext x v; exact (h x v).2
    rw [Order, a, b]
    exact ⟨constant_order 0 0, constant_order 0 0⟩
  | succ n ih =>
    rw [Order] at h ⊢
    exact ⟨ih h.1, ih h.2⟩

-- The estimator is never told a bound. At every sufficiently late
-- stage, ANY completion of the observed triangle yields the true law.
theorem eventually_exact {f : Response} (finite : ∃ d, Order d f) :
    ∃ N, ∀ n ≥ N, ∀ g : Response, Triangle n g f → estimate n g = f := by
  obtain ⟨d, h⟩ := finite
  refine ⟨d, ?_⟩
  intro n ge g data
  rw [local_data data]
  apply estimate_exact
  clear g data
  induction ge with
  | refl => exact h
  | step _ ih => exact raise_order ih

end Laws
