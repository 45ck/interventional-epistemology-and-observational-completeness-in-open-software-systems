import Std

/-!
Which distinctions and choices are logically forced? No primitive for
memory, personal identity, inference, or truth is included in the task.
The surrounding type theory, equality and universal quantifiers remain.
-/
namespace ReasoningConditions

variable {X E A Q M N : Type}

/-- Every total subsequent use of x can be computed from the view e x.
    Use arbitrary output types so that no separation axiom is needed. -/
def Universal (e : X → E) :=
  ∀ (Y : Type) (f : X → Y), ∃ g : E → Y, ∀ x, g (e x) = f x

theorem universal_iff_recover (e : X → E) :
    Universal e ↔ ∃ restore : E → X, ∀ x, restore (e x) = x := by
  constructor
  · exact fun all => all X id
  · rintro ⟨restore, h⟩ Y f
    exact ⟨fun y => f (restore y), fun x => congrArg f (h x)⟩

theorem universal_separates (e : X → E) (all : Universal e) {x y : X}
    (same : e x = e y) : x = y := by
  obtain ⟨r,h⟩ := (universal_iff_recover e).mp all
  exact (h x).symm.trans ((congrArg r same).trans (h y))

/-- With an empty domain the universal claim about every trial is vacuous.
    Even a single actual trial needs a witness of existence. -/
theorem no_cases (empty : X → False) (test : X → Prop) :
    (∀ x, test x) ∧ ¬ ∃ x, test x :=
  ⟨fun x => (empty x).elim, fun ⟨x,_⟩ => empty x⟩

/-- For each reader and memory class, a decoder must give one answer
    that works simultaneously for every pair in that rectangle. -/
def Works (R : X → Q → A → Prop) (e : X → M) (r : Q → N) (d : M → N → A) :=
  ∀ x q, R x q (d (e x) (r q))

def Cell (R : X → Q → A → Prop) (e : X → M) (r : Q → N) (m : M) (n : N) (a : A) :=
  ∀ x q, e x = m → r q = n → R x q a

theorem works_iff_cells (R : X → Q → A → Prop) (e : X → M) (r : Q → N) (d : M → N → A) :
    Works R e r d ↔ ∀ m n, Cell R e r m n (d m n) := by
  constructor
  · rintro h _ _ x q rfl rfl
    exact h x q
  · exact fun h x q => h (e x) (r q) x q rfl rfl

/-- Exact criterion for restricting outputs to a given repertoire.
    Data specifying an acceptable choice at each cell is sufficient. -/
theorem palette_iff (R : X → Q → A → Prop) (e : X → M) (r : Q → N) (use : A → Prop) :
    (∃ d, Works R e r d ∧ ∀ m n, use (d m n)) ↔
    Nonempty (∀ m n, {a : A // use a ∧ Cell R e r m n a}) := by
  constructor
  · rintro ⟨d, ok, allowed⟩
    exact ⟨fun m n => ⟨d m n, allowed m n, (works_iff_cells R e r d).mp ok m n⟩⟩
  · rintro ⟨pick⟩
    exact ⟨fun m n => (pick m n).val,
      (works_iff_cells R e r _).mpr (fun m n => (pick m n).property.2),
      fun m n => (pick m n).property.1⟩

/-- In contrast to supplying data, turning pointwise mere existence into
    a single total decoder uniformly is exactly this choice principle. -/
def Selection :=
  ∀ (I B : Type) (P : I → B → Prop), (∀ i, ∃ b, P i b) → ∃ f : I → B, ∀ i, P i (f i)

def UniformDecoding :=
  ∀ (U V B S T : Type) (R : U → V → B → Prop) (e : U → S) (r : V → T),
    (∀ m n, ∃ a, Cell R e r m n a) → ∃ d, Works R e r d

theorem uniform_iff_selection : UniformDecoding ↔ Selection := by
  constructor
  · intro decode I B P h
    let R : I → Unit → B → Prop := fun i _ b => P i b
    have ok : ∀ i j, ∃ b, Cell R id id i j b := by
      intro i j
      obtain ⟨b, hb⟩ := h i
      refine ⟨b, ?_⟩
      intro x _ eq _
      change x = i at eq
      subst x
      exact hb
    obtain ⟨d, good⟩ := decode I Unit B I Unit R id id ok
    exact ⟨fun i => d i (), fun i => good i ()⟩
  · intro pick U V B S T R e r ok
    obtain ⟨f,hf⟩ := pick (S × T) B (fun p a => Cell R e r p.1 p.2 a)
      (fun p => ok p.1 p.2)
    exact ⟨fun m n => f (m,n), (works_iff_cells R e r _).mpr (fun m n => hf (m,n))⟩

/-- A successful protocol can move all retained information to an
    external record. Behaviour alone cannot locate the storage. -/
theorem externalise (R : X → Q → A → Prop) (e : X → M) (r : Q → N) (d : M → N → A)
    (ok : Works R e r d) :
    ∃ (internalState : X → Unit) (record : X → M) (read : Unit → M → N → A),
      (∀ x q, read (internalState x) (record x) (r q) = d (e x) (r q)) ∧
      ∀ x q, R x q (read (internalState x) (record x) (r q)) :=
  ⟨fun _ => (), e, fun _ => d, fun _ _ => rfl, ok⟩

/- The outside model distinguishes worlds W, prerequisites P and the
   expressions L available to the team, including any it can invent.
   The team sees only observe w. A report is a predicate on expressions,
   with no assumption of effective enumeration or decidable membership. -/
section Inventory
variable {W P L : Type}

def Covers (denote : L → P) (need : W → P → Prop) (w : W) :=
  ∀ p, need w p → ∃ l, denote l = p

def Stable (observe : W → E) (need : W → P → Prop) :=
  ∀ x y, observe x = observe y → ∀ p, need x p ↔ need y p

def Inventory (observe : W → E) (denote : L → P) (need : W → P → Prop)
    (report : E → L → Prop) :=
  ∀ w p, need w p ↔ ∃ l, report (observe w) l ∧ denote l = p

/-- Even an unrestricted semantic inventory needs both expressive
    coverage and evidence that separates all differing requirements. -/
theorem inventory_iff (observe : W → E) (denote : L → P) (need : W → P → Prop) :
    (∃ report, Inventory observe denote need report) ↔
      (∀ w, Covers denote need w) ∧ Stable observe need := by
  constructor
  · rintro ⟨report, ok⟩
    constructor
    · intro w p hp
      obtain ⟨l, _, name⟩ := (ok w p).mp hp
      exact ⟨l, name⟩
    · intro x y same p
      have equal := congrArg (fun e => ∃ l, report e l ∧ denote l = p) same
      exact (ok x p).trans ((Iff.of_eq equal).trans (ok y p).symm)
  · rintro ⟨covers, stable⟩
    refine ⟨fun e l => ∃ v, observe v = e ∧ need v (denote l), ?_⟩
    intro w p
    constructor
    · intro hp
      obtain ⟨l, rfl⟩ := covers w p hp
      exact ⟨l, ⟨w, rfl, hp⟩, rfl⟩
    · rintro ⟨l, ⟨v, same, hv⟩, rfl⟩
      exact (stable v w same _).mp hv

/-- Checking whether anything is missing can require less information
    than identifying the requirements. Only the coverage verdict itself
    has to be constant on each class of identical records. -/
theorem coverage_iff (observe : W → E) (denote : L → P) (need : W → P → Prop) :
    (∃ certify : E → Prop, ∀ w, certify (observe w) ↔ Covers denote need w) ↔
      ∀ x y, observe x = observe y → (Covers denote need x ↔ Covers denote need y) := by
  constructor
  · rintro ⟨certify, ok⟩ x y same
    exact (ok x).symm.trans ((Iff.of_eq (congrArg certify same)).trans (ok y))
  · intro h
    refine ⟨fun e => ∃ w, observe w = e ∧ Covers denote need w, fun x => ?_⟩
    constructor
    · rintro ⟨w, same, hw⟩
      exact (h w x same).mp hw
    · exact fun hx => ⟨x, rfl, hx⟩

/-- Keep all named facts intact. The additional unnamed prerequisite
    is needed precisely in worlds carrying the extra bit. -/
def extendedNeed (known : W → L → Prop) (v : W × Bool) : Option L → Prop
  | some l => known v.1 l
  | none => v.2 = true

theorem named_facts_unchanged (known : W → L → Prop) (w : W) (l : L) (b : Bool) :
    extendedNeed known (w, b) (some l) ↔ known w l := Iff.rfl

theorem hidden_coverage (known : W → L → Prop) (w : W) (b : Bool) :
    Covers some (extendedNeed known) (w, b) ↔ b = false := by
  cases b
  · refine ⟨fun _ => rfl, ?_⟩
    rintro _ (_ | l) hp
    · exact False.elim (Bool.false_ne_true hp)
    · exact ⟨l, rfl⟩
  · constructor
    · intro ok
      obtain ⟨_, impossible⟩ := ok none rfl
      cases impossible
    · intro impossible
      cases impossible

/-- Even a predicate on the entire old world, including arbitrary
    summaries of every named fact, cannot certify both extensions. -/
theorem no_self_coverage (known : W → L → Prop) (w : W) :
    ¬ ∃ certify : W → Prop, ∀ v : W × Bool,
      certify v.1 ↔ Covers some (extendedNeed known) v := by
  rintro ⟨certify, ok⟩
  have yes : certify w := (ok (w, false)).mpr ((hidden_coverage known w false).mpr rfl)
  exact Bool.false_ne_true ((hidden_coverage known w true).mp ((ok (w, true)).mp yes)).symm

/-- Expand the finite search directly to make its logical dependencies
    inspectable independently of the library simplification lemmas. -/
private theorem scan_iff (f : W → Bool) (xs : List W) :
    xs.any f = true ↔ ∃ v, v ∈ xs ∧ f v = true := by
  induction xs with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_, h, _⟩
      cases h
  | cons x xs ih =>
    change (f x || xs.any f) = true ↔ _
    cases h : f x with
    | true => exact ⟨fun _ => ⟨x, .head _, h⟩, fun _ => rfl⟩
    | false =>
      constructor
      · intro ok
        obtain ⟨v, hv, good⟩ := ih.mp ok
        exact ⟨v, .tail _ hv, good⟩
      · rintro ⟨v, hv, good⟩
        cases hv with
        | head => exact False.elim (Bool.false_ne_true (h.symm.trans good))
        | tail _ t => exact ih.mpr ⟨v, t, good⟩

/-- Sufficient finite data for an effective membership test. The
    completeness of worlds and correctness of the need test are inputs.
    The exhaustive search itself needs neither a choice oracle nor
    an equality test on prerequisites. -/
theorem finite_inventory_iff [DecidableEq E] (worlds : List W)
    (allWorlds : ∀ w, w ∈ worlds) (observe : W → E) (denote : L → P)
    (need : W → P → Prop) [DecidableRel need] :
    Inventory observe denote need
      (fun e l => worlds.any (fun v => decide (observe v = e ∧ need v (denote l))) = true) ↔
      (∀ w, Covers denote need w) ∧ Stable observe need := by
  constructor
  · exact fun ok => (inventory_iff observe denote need).mp ⟨_, ok⟩
  · rintro ⟨covers, stable⟩ w p
    constructor
    · intro hp
      obtain ⟨l, rfl⟩ := covers w p hp
      exact ⟨l, (scan_iff _ worlds).mpr ⟨w, allWorlds w, decide_eq_true ⟨rfl, hp⟩⟩, rfl⟩
    · rintro ⟨l, h, rfl⟩
      obtain ⟨v, _, good⟩ := (scan_iff _ worlds).mp h
      obtain ⟨same, hv⟩ := of_decide_eq_true good
      exact (stable v w same _).mp hv

end Inventory
end ReasoningConditions
