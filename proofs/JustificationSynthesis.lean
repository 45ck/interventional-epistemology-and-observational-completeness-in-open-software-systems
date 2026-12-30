import Std

/- Inverse problem. Which families of predicates are exactly the solutions
   of a monotone equation? Predicate equality is pointwise. A family must
   respect this equality. We prove that necessity and use it explicitly in
   the converse, without identifying logically equivalent predicates by an
   equality axiom. No witness is selected across a family of existentials. -/
namespace JustificationSynthesis

universe u
variable {C : Type u}
abbrev Claims (C : Type u) := C → Prop
abbrev Family (C : Type u) := Claims C → Prop
abbrev Operator (C : Type u) := Claims C → Claims C
def Sub (p q : Claims C) := ∀ i, p i → q i
def Same (p q : Claims C) := ∀ i, p i ↔ q i
def Monotone (F : Operator C) := ∀ {p q}, Sub p q → Sub (F p) (F q)
def Idempotent (F : Operator C) := ∀ p, Same (F (F p)) (F p)

variable (S : Family C)
def Extensional := ∀ {p q}, S p → Same p q → S q
def Realizes (F : Operator C) := ∀ p, S p ↔ Same p (F p)
def cut (x : Claims C) : Claims C :=
  fun i => ∃ p, S p ∧ Sub p x ∧ p i
def LeastAbove (a p : Claims C) :=
  S p ∧ Sub a p ∧ ∀ q, S q → Sub a q → Sub p q
def AdmitsJoins := ∀ x, ∃ p, LeastAbove S (cut S x) p

/-- For each x, intersect the members of S containing the cut. -/
def retract (x : Claims C) : Claims C :=
  fun i => ∀ p, S p → Sub (cut S x) p → p i

theorem cut_mono : Monotone (cut S) := by
  rintro x y h i ⟨p, hp, sub, pi⟩
  exact ⟨p, hp, fun j hj => h j (sub j hj), pi⟩

theorem retract_mono : Monotone (retract S) :=
  fun h _ hi p hp sub => hi p hp (fun j hj => sub j (cut_mono S h j hj))

theorem retract_on_member {p : Claims C} (hp : S p) : Same p (retract S p) := by
  intro i
  constructor
  · exact fun pi q _ sub => sub i ⟨p, hp, fun _ h => h, pi⟩
  · intro hi
    apply hi p hp
    rintro j ⟨q, _, sub, qj⟩
    exact sub j qj

variable {F : Operator C}

theorem necessary_extensional (m : Monotone F) (r : Realizes S F) : Extensional S := by
  intro p q hp eq
  have fixed := (r p).mp hp
  exact (r q).mpr (fun i => ⟨fun h =>
      m (fun j => (eq j).mp) i ((fixed i).mp ((eq i).mpr h)),
    fun h => (eq i).mp ((fixed i).mpr (m (fun j => (eq j).mpr) i h))⟩)

/-- Intersection of pre-fixed supersets. For a post-fixed input a, this
    is the least fixed point above a. -/
def hull (F : Operator C) (a : Claims C) : Claims C :=
  fun i => ∀ p, Sub a p → Sub (F p) p → p i

theorem hull_least (m : Monotone F) (r : Realizes S F) {a : Claims C}
    (post : Sub a (F a)) : LeastAbove S a (hull F a) := by
  have contains : Sub a (hull F a) := fun i h p sub _ => sub i h
  have pre : Sub (F (hull F a)) (hull F a) :=
    fun i h p sub closed => closed i (m (fun _ hi => hi p sub closed) i h)
  have fixed : Same (hull F a) (F (hull F a)) :=
    fun i => ⟨fun h => h _ (fun j hj => m contains j (post j hj)) (m pre), pre i⟩
  exact ⟨(r _).mpr fixed, contains, fun p hp sub _ h =>
    h p sub (fun j => ((r p).mp hp j).mpr)⟩

theorem necessary (m : Monotone F) (r : Realizes S F) : AdmitsJoins S := by
  intro x
  refine ⟨_, hull_least S m r ?_⟩
  rintro i ⟨p, hp, sub, hi⟩
  exact m (p := p) (q := cut S x) (fun _ h => ⟨p, hp, sub, h⟩) i (((r p).mp hp i).mp hi)

theorem retract_least (ext : Extensional S) (joins : AdmitsJoins S) (x : Claims C) :
    LeastAbove S (cut S x) (retract S x) := by
  obtain ⟨p, hp, sub, least⟩ := joins x
  have eq : Same p (retract S x) :=
    fun i => ⟨fun h q hq sq => least q hq sq i h, fun h => h p hp sub⟩
  exact ⟨ext hp eq, fun i h q _ sq => sq i h, fun q hq sq _ h => h q hq sq⟩

theorem sufficient (ext : Extensional S) (joins : AdmitsJoins S) :
    Monotone (retract S) ∧ Idempotent (retract S) ∧ Realizes S (retract S) := by
  have inside (x : Claims C) := (retract_least S ext joins x).1
  exact ⟨retract_mono S, fun x i => (retract_on_member S (inside x) i).symm,
    fun p => ⟨retract_on_member S, fun h => ext (inside p) (fun i => (h i).symm)⟩⟩

theorem realizable_iff :
    (∃ F, Monotone F ∧ Realizes S F) ↔ Extensional S ∧ AdmitsJoins S := by
  constructor
  · rintro ⟨F, m, r⟩
    exact ⟨necessary_extensional S m r, necessary S m r⟩
  · rintro ⟨ext, joins⟩
    exact ⟨retract S, retract_mono S, (sufficient S ext joins).2.2⟩

end JustificationSynthesis
