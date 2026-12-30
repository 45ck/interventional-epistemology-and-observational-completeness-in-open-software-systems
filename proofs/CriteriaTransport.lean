import Std

/- Observable records and the options they concern may have different
   types. A verdict is a subset of options. Empty and full verdicts are
   allowed. No order, scores, truth labels or designated answers enter. -/
namespace CriteriaTransport

universe u v w z
variable {G : Type u} {R : Type v} {X : Type w} {I : Type z}

/-- Only the laws of the induced transformations are needed. Two names
    for identical transformations need not be equal in G. -/
structure Action (G : Type u) (R : Type v) (X : Type w) where
  recMap : G → R → R
  optMap : G → X → X
  unit : G
  comp : G → G → G
  inv : G → G
  recUnit : ∀ r, recMap unit r = r
  optUnit : ∀ x, optMap unit x = x
  recComp : ∀ g h r, recMap (comp g h) r = recMap g (recMap h r)
  optComp : ∀ g h x, optMap (comp g h) x = optMap g (optMap h x)
  recUndo : ∀ g r, recMap (inv g) (recMap g r) = r
  optUndo : ∀ g x, optMap (inv g) (optMap g x) = x

abbrev Rule (R : Type v) (X : Type w) := R → X → Prop
variable (a : Action G R X)

def Equivariant (F : Rule R X) :=
  ∀ g r x, F (a.recMap g r) (a.optMap g x) ↔ F r x

def Invariant (r : R) (A : X → Prop) :=
  ∀ g, a.recMap g r = r → ∀ x, A (a.optMap g x) ↔ A x

def Possible (r : R) (A : X → Prop) :=
  ∃ F : Rule R X, Equivariant a F ∧ ∀ x, F r x ↔ A x

def Orbit (r : R) (x y : X) :=
  ∃ g, a.recMap g r = r ∧ a.optMap g x = y

def Extend (r : R) (A : X → Prop) : Rule R X :=
  fun s y => ∃ g x, a.recMap g r = s ∧ a.optMap g x = y ∧ A x

variable {F H : Rule R X} {r s : R} {A : X → Prop}

theorem restriction_invariant (e : Equivariant a F) (same : ∀ x, F r x ↔ A x) :
    Invariant a r A := by
  intro g fix x
  have h := e g r x
  rw [fix] at h
  exact (same _).symm.trans (h.trans (same x))

theorem extend_forward (g : G) (y : X) (h : Extend a r A s y) :
    Extend a r A (a.recMap g s) (a.optMap g y) := by
  obtain ⟨k, x, rfl, rfl, hx⟩ := h
  exact ⟨a.comp g k, x, a.recComp g k r, a.optComp g k x, hx⟩

theorem extend_equivariant (r : R) (A : X → Prop) : Equivariant a (Extend a r A) := by
  intro g s y
  refine ⟨fun h => ?_, extend_forward a g y⟩
  have back := extend_forward a (a.inv g) _ h
  rw [a.recUndo, a.optUndo] at back
  exact back

theorem extend_off_orbit (unrelated : ¬ ∃ g, a.recMap g r = s) (y : X) :
    ¬ Extend a r A s y := by
  rintro ⟨g, _, h, _, _⟩
  exact unrelated ⟨g, h⟩

theorem extend_at (h : Invariant a r A) (y : X) : Extend a r A r y ↔ A y := by
  constructor
  · rintro ⟨g, x, fix, rfl, hx⟩
    exact (h g fix x).mpr hx
  · exact fun hy => ⟨a.unit, y, a.recUnit r, a.optUnit y, hy⟩

theorem possible_iff_invariant (r : R) (A : X → Prop) :
    Possible a r A ↔ Invariant a r A := by
  constructor
  · rintro ⟨_, e, same⟩
    exact restriction_invariant a e same
  · exact fun h => ⟨Extend a r A, extend_equivariant a r A, extend_at a h⟩

/-- A possible verdict contains exactly the union of the stabilizer
    orbits of its members. This also covers an empty union. -/
theorem possible_iff_union (r : R) (A : X → Prop) :
    Possible a r A ↔ ∀ y, A y ↔ ∃ x, A x ∧ Orbit a r x y := by
  constructor
  · intro p y
    have h := (possible_iff_invariant a r A).mp p
    constructor
    · exact fun hy => ⟨y, hy, a.unit, a.recUnit r, a.optUnit y⟩
    · rintro ⟨x, hx, g, fix, rfl⟩
      exact (h g fix x).mpr hx
  · intro union
    refine ⟨Extend a r A, extend_equivariant a r A, ?_⟩
    intro y
    refine Iff.trans ?_ (union y).symm
    constructor
    · rintro ⟨g, x, fix, eq, hx⟩
      exact ⟨x, hx, g, fix, eq⟩
    · rintro ⟨x, hx, g, fix, eq⟩
      exact ⟨g, x, fix, eq, hx⟩

/-- Equivariance forces precisely the indicated dependencies between
    options. A single orbit supplies a separating rule when they differ. -/
theorem forced_iff_orbit (r : R) (x y : X) :
    (∀ F : Rule R X, Equivariant a F → F r x → F r y) ↔ Orbit a r x y := by
  constructor
  · intro forced
    let A : X → Prop := fun z => z = x
    have hx : Extend a r A r x := ⟨a.unit, x, a.recUnit r, a.optUnit x, rfl⟩
    obtain ⟨g, z, fix, eq, hz⟩ := forced _ (extend_equivariant a r A) hx
    exact ⟨g, fix, (congrArg (a.optMap g) hz).symm.trans eq⟩
  · rintro ⟨g, fix, rfl⟩ F e hx
    have h := (e g r x).mpr hx
    rw [fix] at h
    exact h

theorem no_absolute_verdict (r : R) (x : X) :
    (∃ F : Rule R X, Equivariant a F ∧ F r x) ∧
    (∃ F : Rule R X, Equivariant a F ∧ ¬ F r x) :=
  ⟨⟨fun _ _ => True, fun _ _ _ => Iff.rfl, True.intro⟩,
   ⟨fun _ _ => False, fun _ _ _ => Iff.rfl, fun f => f⟩⟩

/- With one supplied representative per record orbit, invariant answers
   at the representatives can be picked independently. This yields a
   product formula in finite cases, up to pointwise agreement of tables. -/
variable {rep : I → R}

theorem family_iff (distinct : ∀ i j g, a.recMap g (rep i) = rep j → i = j)
    (V : I → X → Prop) :
    (∃ F : Rule R X, Equivariant a F ∧ ∀ i x, F (rep i) x ↔ V i x) ↔
    ∀ i, Invariant a (rep i) (V i) := by
  constructor
  · rintro ⟨_, e, same⟩ i
    exact restriction_invariant a e (same i)
  · intro h
    refine ⟨fun s y => ∃ i, Extend a (rep i) (V i) s y, ?_, ?_⟩
    · intro g s y
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, (extend_equivariant a _ _ g s y).mp hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, (extend_equivariant a _ _ g s y).mpr hi⟩
    · intro j y
      constructor
      · rintro ⟨i, g, x, eq, rfl, hx⟩
        have ij := distinct i j g eq
        subst j
        exact (h i g eq x).mpr hx
      · exact fun hy => ⟨j, (extend_at a (h j) y).mpr hy⟩

theorem family_determines_rule (cover : ∀ s, ∃ i g, a.recMap g (rep i) = s)
    (e : Equivariant a F) (d : Equivariant a H)
    (same : ∀ i x, F (rep i) x ↔ H (rep i) x) (s : R) (y : X) : F s y ↔ H s y := by
  obtain ⟨i, g, rfl⟩ := cover s
  have reduced := same i (a.optMap (a.inv g) y)
  have hf := e (a.inv g) (a.recMap g (rep i)) y
  have hh := d (a.inv g) (a.recMap g (rep i)) y
  rw [a.recUndo] at hf hh
  exact hf.symm.trans (reduced.trans hh)

end CriteriaTransport
