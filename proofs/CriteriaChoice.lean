import Std

/- A menu is a predicate. A choice observation records every selected
   option, including ties. No order or correctness predicate is supplied
   to the behavioural tests. -/
namespace CriteriaChoice

universe u v
variable {A : Type u} {B : Type v}
abbrev Menu (A : Type u) := A → Prop
abbrev Choice (A : Type u) := Menu A → Menu A
def Sub (S T : Menu A) := ∀ x, S x → T x
def Pair (x y : A) : Menu A := fun z => z = x ∨ z = y
def Revealed (C : Choice A) (x y : A) := C (Pair x y) x

/-- An empty menu automatically has no selected option. On infinite
    menus the second clause requires attainment, a substantive premise. -/
structure Valid (C : Choice A) : Prop where
  inside : ∀ S, Sub (C S) S
  picks : ∀ S, (∃ x, S x) → ∃ x, C S x

def Alpha (C : Choice A) :=
  ∀ S T, Sub S T → ∀ x, C T x → S x → C S x

def Beta (C : Choice A) :=
  ∀ S T, Sub S T → ∀ x y, C S x → C S y → C T y → C T x

/-- If x was chosen with y available, a choice of y with x available
    must include x as well. The two menus need not be nested. -/
def WARP (C : Choice A) :=
  ∀ S T x y, C S x → S y → C T y → T x → C T x

structure TotalPreorder (R : A → A → Prop) : Prop where
  total : ∀ x y, R x y ∨ R y x
  trans : ∀ x y z, R x y → R y z → R x z

def Fits (C : Choice A) (R : A → A → Prop) :=
  ∀ S x, C S x ↔ S x ∧ ∀ y, S y → R x y

def Rationalizable (C : Choice A) :=
  ∃ R, TotalPreorder R ∧ Fits C R

variable {C : Choice A} {R Q : A → A → Prop}

theorem total_refl (r : TotalPreorder R) (x : A) : R x x :=
  (r.total x x).elim id id

theorem fits_warp (r : TotalPreorder R) (f : Fits C R) : WARP C := by
  intro S T x y hx sy hy tx
  exact (f T x).mpr ⟨tx, fun z tz =>
    r.trans x y z ((f S x).mp hx |>.2 y sy) ((f T y).mp hy |>.2 z tz)⟩

theorem warp_iff_alpha_beta (h : Valid C) : WARP C ↔ Alpha C ∧ Beta C := by
  constructor
  · intro w
    constructor
    · intro S T st x hx sx
      obtain ⟨y, hy⟩ := h.picks S ⟨x, sx⟩
      exact w T S x y hx (st y (h.inside S y hy)) hy sx
    · intro S T st x y hx hy ty
      exact w S T x y hx (h.inside S y hy) ty (st x (h.inside S x hx))
  · rintro ⟨a, b⟩ S T x y hx sy hy tx
    have ps : Sub (Pair x y) S := by
      rintro z (rfl | rfl)
      · exact h.inside S _ hx
      · exact sy
    have pt : Sub (Pair x y) T := by
      rintro z (rfl | rfl)
      · exact tx
      · exact h.inside T _ hy
    exact b _ T pt x y (a _ S ps x hx (.inl rfl)) (a _ T pt y hy (.inr rfl)) hy

theorem revealed_total (h : Valid C) (w : WARP C) (x y : A) :
    Revealed C x y ∨ Revealed C y x := by
  obtain ⟨z, hz⟩ := h.picks (Pair x y) ⟨x, .inl rfl⟩
  rcases h.inside _ z hz with rfl | rfl
  · exact .inl hz
  · have rev : Sub (Pair z x) (Pair x z) := fun _ hz' => Or.symm hz'
    exact .inr ((warp_iff_alpha_beta h).mp w |>.1 _ _ rev z hz (.inl rfl))

/-- A comparison observed on any menu is recovered on its pair.
    Conversely the pair itself is a witnessing menu. -/
theorem revealed_iff_observed (h : Valid C) (w : WARP C) (x y : A) :
    Revealed C x y ↔ ∃ S, C S x ∧ S y := by
  constructor
  · exact fun xy => ⟨Pair x y, xy, .inr rfl⟩
  · rintro ⟨S, hx, sy⟩
    have ps : Sub (Pair x y) S := by
      rintro z (rfl | rfl)
      · exact h.inside S _ hx
      · exact sy
    exact (warp_iff_alpha_beta h).mp w |>.1 _ S ps x hx (.inl rfl)

/-- The only extra menu needed to link two pair comparisons is the
    triple. A selected member of the triple gives a starting point. -/
theorem revealed_trans (h : Valid C) (w : WARP C) (x y z : A)
    (xy : Revealed C x y) (yz : Revealed C y z) : Revealed C x z := by
  let S : Menu A := fun t => t = x ∨ t = y ∨ t = z
  have sx : S x := .inl rfl
  have sy : S y := .inr (.inl rfl)
  have sz : S z := .inr (.inr rfl)
  have liftY : C S y → C S x := fun cy => w (Pair x y) S x y xy (.inr rfl) cy sx
  have liftZ : C S z → C S y := fun cz => w (Pair y z) S y z yz (.inr rfl) cz sy
  obtain ⟨t, ht⟩ := h.picks S ⟨x, sx⟩
  refine (revealed_iff_observed h w x z).mpr ⟨S, ?_, sz⟩
  rcases h.inside S t ht with e | e | e
  · exact e ▸ ht
  · exact liftY (e ▸ ht)
  · exact liftY (liftZ (e ▸ ht))

theorem revealed_fits (h : Valid C) (w : WARP C) : Fits C (Revealed C) := by
  intro S x
  constructor
  · intro hx
    exact ⟨h.inside S x hx, fun y sy => (revealed_iff_observed h w x y).mpr ⟨S, hx, sy⟩⟩
  · rintro ⟨sx, best⟩
    obtain ⟨y, hy⟩ := h.picks S ⟨x, sx⟩
    exact w (Pair x y) S x y (best y (h.inside S y hy)) (.inr rfl) hy sx

theorem reconstruction_iff (h : Valid C) :
    WARP C ↔ TotalPreorder (Revealed C) ∧ Fits C (Revealed C) :=
  ⟨fun w => ⟨⟨revealed_total h w, revealed_trans h w⟩, revealed_fits h w⟩,
   fun p => fits_warp p.1 p.2⟩

theorem rationalizable_iff_warp (h : Valid C) : Rationalizable C ↔ WARP C := by
  constructor
  · rintro ⟨_, r, f⟩
    exact fits_warp r f
  · exact fun w => ⟨Revealed C, (reconstruction_iff h).mp w⟩

theorem rationalizable_iff_alpha_beta (h : Valid C) :
    Rationalizable C ↔ Alpha C ∧ Beta C :=
  (rationalizable_iff_warp h).trans (warp_iff_alpha_beta h)

theorem pair_identifies (r : TotalPreorder R) (f : Fits C R) (x y : A) :
    Revealed C x y ↔ R x y := by
  constructor
  · exact fun hx => ((f (Pair x y) x).mp hx).2 y (.inr rfl)
  · intro xy
    refine (f (Pair x y) x).mpr ⟨.inl rfl, ?_⟩
    rintro z (rfl | rfl)
    · exact total_refl r _
    · exact xy

/-- Pointwise uniqueness avoids any function or proposition
    extensionality premise. It concerns the order, not its numerical scale. -/
theorem order_unique (r : TotalPreorder R) (f : Fits C R)
    (q : TotalPreorder Q) (g : Fits C Q) (x y : A) : R x y ↔ Q x y :=
  (pair_identifies r f x y).symm.trans (pair_identifies q g x y)

/-- Any relabelling preserving pair answers preserves the identified
    comparisons. Surjectivity is unnecessary for the compared options. -/
theorem preserves_order {D : Choice B} {P : B → B → Prop} (e : A → B)
    (same : ∀ x y, C (Pair x y) x ↔ D (Pair (e x) (e y)) (e x))
    (r : TotalPreorder R) (f : Fits C R) (p : TotalPreorder P) (g : Fits D P)
    (x y : A) : R x y ↔ P (e x) (e y) :=
  (pair_identifies r f x y).symm.trans ((same x y).trans (pair_identifies p g _ _))

/- Logical cost of unrestricted menus. A strict comparison plus a winner
   on every inhabited predicate menu implies excluded middle. This argument
   needs the ability to offer an option conditional on an arbitrary Prop.
   A table of decidable finite menus need not support that operation. -/
theorem strict_implies_em (h : Valid C) (a : Alpha C) (x y : A)
    (loses : ¬ Revealed C x y) (p : Prop) : p ∨ ¬ p := by
  let S : Menu A := fun t => t = x ∨ (t = y ∧ p)
  obtain ⟨t, ht⟩ := h.picks S ⟨x, .inl rfl⟩
  rcases h.inside S t ht with e | ⟨_, hp⟩
  · right
    intro hp
    have ps : Sub (Pair x y) S := fun _ hw =>
      hw.elim Or.inl (fun ey => .inr ⟨ey, hp⟩)
    exact loses (a _ _ ps x (e ▸ ht) (.inl rfl))
  · exact .inl hp

/-- The lower bound is exact even on two options. Excluded middle
    suffices to choose true whenever present, and false otherwise. -/
theorem strict_choice_iff_em :
    (∃ C : Choice Bool, Valid C ∧ Rationalizable C ∧ ¬ Revealed C false true) ↔
    ∀ p : Prop, p ∨ ¬ p := by
  constructor
  · rintro ⟨C, h, r, loses⟩
    have a := ((rationalizable_iff_alpha_beta h).mp r).1
    exact strict_implies_em h a false true loses
  · intro em
    let R : Bool → Bool → Prop := fun x y => y = true → x = true
    let C : Choice Bool := fun S x => S x ∧ ∀ y, S y → R x y
    have r : TotalPreorder R := by
      constructor
      · intro x y
        cases x with
        | false => exact .inr (fun e => Bool.noConfusion e)
        | true => exact .inl (fun _ => rfl)
      · exact fun _ _ _ xy yz zt => xy (yz zt)
    have f : Fits C R := fun _ _ => Iff.rfl
    refine ⟨C, ⟨fun _ _ hx => hx.1, ?_⟩, ⟨R, r, f⟩, ?_⟩
    · rintro S ⟨x, hx⟩
      rcases em (S true) with ht | ht
      · exact ⟨true, ht, fun _ _ _ => rfl⟩
      · exact ⟨x, hx, fun _ hy e => (ht (e ▸ hy)).elim⟩
    · exact fun h => Bool.noConfusion ((pair_identifies r f false true).mp h rfl)

theorem all_tied_control (A : Type u) :
    Valid (fun S : Menu A => S) ∧ WARP (fun S : Menu A => S) ∧
    (∀ x y : A, Revealed (fun S => S) x y) :=
  ⟨⟨fun _ _ hx => hx, fun _ hs => hs⟩, fun _ _ _ _ _ _ _ tx => tx,
    fun _ _ => .inl rfl⟩

end CriteriaChoice
