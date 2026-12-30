import Std

/- The argument positions can depend on the predicate. Names do not
   come with a unique-name axiom. Polarity and the distinction between
   relation symbols belong to the observation protocol. -/
namespace DistinctionEvidence

variable {N S X Y : Type} {I : S → Type}

structure Data (N : Type) (I : S → Type) where
  pos : ∀ s, (I s → N) → Prop
  neg : ∀ s, (I s → N) → Prop

def Fits (d : Data N I) (e : N → X) :=
  ∃ r : ∀ s, (I s → X) → Prop,
    (∀ s t, d.pos s t → r s (e ∘ t)) ∧ (∀ s u, d.neg s u → ¬ r s (e ∘ u))

def Safe (d : Data N I) (same : N → N → Prop) :=
  ∀ s t u, d.pos s t → d.neg s u → ¬ ∀ i, same (t i) (u i)

variable (d : Data N I)

theorem fits_iff (e : N → X) :
    Fits d e ↔ Safe d (fun a b => e a = e b) := by
  constructor
  · rintro ⟨r, hp, hn⟩ s t u h k same
    have eq : e ∘ t = e ∘ u := funext same
    exact hn s u k (eq ▸ hp s t h)
  · intro safe
    refine ⟨fun s row => ∃ t, d.pos s t ∧ e ∘ t = row, ?_, ?_⟩
    · exact fun s t h => ⟨t,h,rfl⟩
    · rintro s u k ⟨t,h,eq⟩
      exact safe s t u h k (fun i => congrFun eq i)

/-- Every equivalence relation passing the collision test is the
    kernel of a realisation. Conversely every realisation passes. -/
theorem partition_iff (q : Setoid N) :
    Fits d (Quotient.mk q) ↔ Safe d q.r := by
  rw [fits_iff]
  constructor
  · exact fun h s t u p n eq => h s t u p n (fun i => Quotient.sound (eq i))
  · exact fun h s t u p n eq => h s t u p n (fun i => Quotient.exact (eq i))

theorem refine_names (e : N → X) (f : N → Y)
    (ok : Fits d e) (refines : ∀ a b, f a = f b → e a = e b) : Fits d f :=
  (fits_iff d f).mpr (fun s t u hp hn same =>
    (fits_iff d e).mp ok s t u hp hn (fun i => refines _ _ (same i)))

theorem consistent_iff :
    (∃ (X : Type) (_ : X) (e : N → X), Fits d e) ↔
      ∀ s t, d.pos s t → ¬ d.neg s t := by
  constructor
  · rintro ⟨_, _, e, ok⟩ s t p n
    exact (fits_iff d e).mp ok s t t p n (fun _ => rfl)
  · intro h
    refine ⟨Option N, none, some, (fits_iff d some).mpr ?_⟩
    intro s t u p n same
    have eq : t = u := funext (fun i => Option.some.inj (same i))
    exact h s u (eq ▸ p) n

theorem singleton_iff :
    Fits d (fun _ => ()) ↔ ∀ s t u, d.pos s t → ¬ d.neg s u := by
  constructor
  · intro h s t u p n
    exact (fits_iff d _).mp h s t u p n (fun _ => rfl)
  · exact fun h => (fits_iff d _).mpr (fun s t u p n _ => h s t u p n)

/-- If merging only x and y is possible, it refutes necessity.
    Otherwise every fitting interpretation separates that pair. -/
def merge [DecidableEq N] (x y z : N) : N := if z = y then x else z

theorem forces_pair_iff [DecidableEq N] (x y : N) :
    (∀ (X : Type) (e : N → X), Fits d e → e x ≠ e y) ↔ ¬ Fits d (merge x y) := by
  constructor
  · exact fun h fits => h N _ fits (by simp [merge])
  · intro bad X e ok eq
    have fixed : ∀ z, e (merge x y z) = e z := by
      intro z
      unfold merge
      split
      · next same => exact eq.trans (congrArg e same.symm)
      · rfl
    apply bad
    exact refine_names d e _ ok (fun a b h =>
      ((fixed a).symm.trans (congrArg e h)).trans (fixed b))

/-- A concrete example with three names and one relation. The data
    R(a,a) and ¬R(b,c) do not identify any single compulsory pair. -/
inductive Name | a | b | c
def Trial (e : Name → X) := ∃ r : X → X → Prop, r (e .a) (e .a) ∧ ¬ r (e .b) (e .c)

theorem some_difference (e : Name → X) (ok : Trial e) :
    ¬ (e .a = e .b ∧ e .a = e .c) := by
  obtain ⟨r,h,k⟩ := ok
  rintro ⟨p,q⟩
  exact k (by rw [← p, ← q]; exact h)

theorem no_fixed_pair (i j : Name) : ∃ e : Name → Bool, Trial e ∧ e i = e j := by
  let p : Name → Bool | .a => true | _ => false
  let q : Name → Bool | .b => true | _ => false
  let r : Name → Bool | .c => true | _ => false
  have hp : Trial p := ⟨fun x _ => x = true, rfl, Bool.false_ne_true⟩
  have hq : Trial q := ⟨fun x _ => x = false, rfl, fun h => Bool.false_ne_true h.symm⟩
  have hr : Trial r := ⟨fun _ y => y = false, rfl, fun h => Bool.false_ne_true h.symm⟩
  cases i <;> cases j <;> first | exact ⟨p,hp,rfl⟩ | exact ⟨q,hq,rfl⟩ | exact ⟨r,hr,rfl⟩

end DistinctionEvidence
