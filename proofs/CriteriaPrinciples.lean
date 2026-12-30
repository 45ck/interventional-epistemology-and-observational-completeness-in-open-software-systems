import Std

/- A criterion and a set of optional principles are different objects.
   A unique survivor is a conditional conclusion. Its premises can be
   recovered by separating it from every rival. -/
namespace CriteriaPrinciples

universe u v
variable {Law : Type u} {Rule : Type v}
abbrev Pack (Law : Type u) := Law → Prop
variable (holds : Rule → Law → Prop)
def Fits (P : Pack Law) (r : Rule) := ∀ l, P l → holds r l
def Alone (P : Pack Law) (r : Rule) := Fits holds P r ∧ ∀ s, Fits holds P s → s = r
def Cuts (P : Pack Law) (r : Rule) := ∃ l, P l ∧ ¬ holds r l
def Covers (P : Pack Law) (bad : Rule → Prop) := ∀ s, bad s → Cuts holds P s

variable {P Q : Pack Law} {r : Rule}

theorem cut_excludes (cut : Cuts holds P r) : ¬ Fits holds P r := by
  obtain ⟨l,h,d⟩ := cut
  exact fun fit => d (fit l h)

theorem sufficient [DecidableEq Rule] (ok : Fits holds P r)
    (cover : Covers holds P (fun s => s ≠ r)) : Alone holds P r := by
  refine ⟨ok,fun s fit => ?_⟩
  by_cases h : s = r
  · exact h
  · exact (cut_excludes holds (cover s h) fit).elim

/-- The converse uses a complete list and decidable satisfaction. -/
theorem miss_iff (ls : List Law) (all : ∀ l, P l ↔ l ∈ ls)
    (test : ∀ l, Decidable (holds r l)) : ¬ Fits holds P r ↔ Cuts holds P r := by
  refine ⟨fun no => ?_,cut_excludes holds⟩
  have absent : ¬ ∀ l ∈ ls, holds r l := fun every =>
    no (fun l h => every l ((all l).mp h))
  have some : ∃ l ∈ ls, ¬ holds r l := by
    clear no all
    induction ls with
    | nil => exact (absent (fun _ h => nomatch h)).elim
    | cons l rest ih =>
      cases test l with
      | isFalse fail => exact ⟨l,.head _,fail⟩
      | isTrue ok =>
        have tail : ¬ ∀ x ∈ rest, holds r x := by
          intro good
          apply absent
          intro x h
          cases h with
          | head => exact ok
          | tail _ h => exact good x h
        obtain ⟨x,h,f⟩ := ih tail
        exact ⟨x,.tail l h,f⟩
  obtain ⟨l,h,f⟩ := some
  exact ⟨l,(all l).mpr h,f⟩

theorem alone_iff [DecidableEq Rule] (ls : List Law) (all : ∀ l, P l ↔ l ∈ ls)
    (test : ∀ s l, Decidable (holds s l)) :
    Alone holds P r ↔ Fits holds P r ∧ Covers holds P (fun s => s ≠ r) :=
  ⟨fun h => ⟨h.1, fun s bad => (miss_iff holds ls all (test s)).mp
    (fun fit => bad (h.2 s fit))⟩,fun h => sufficient holds h.1 h.2⟩

def Drop (P : Pack Law) (l : Law) : Pack Law := fun x => P x ∧ x ≠ l
def Weaker (Q P : Pack Law) := (∀ x, Q x → P x) ∧ ∃ x, P x ∧ ¬ Q x

/-- Used for both unique solutions and inconsistencies. Once one of
    these conclusions holds, relaxing the premises cannot remove a model. -/
theorem single_deletion (property : Pack Law → Prop)
    (interval : ∀ Q R, (∀ x, Q x → R x) → (∀ x, R x → P x) →
      property Q → property R) :
    (∀ Q, Weaker Q P → ¬ property Q) ↔ ∀ l, P l → ¬ property (Drop P l) := by
  constructor
  · exact fun h l pl => h _ ⟨fun _ m => m.1,l,pl,fun m => m.2 rfl⟩
  · rintro each Q ⟨sub,l,pl,missing⟩ yes
    apply each l pl
    exact interval Q _ (fun x q => ⟨sub x q,fun eq => missing (eq ▸ q)⟩) (fun _ m => m.1) yes

theorem minimal_alone (ok : Fits holds P r) :
    (∀ Q, Weaker Q P → ¬ Alone holds Q r) ↔ ∀ l, P l → ¬ Alone holds (Drop P l) r :=
  single_deletion (fun Q => Alone holds Q r) (fun _ _ sub le h =>
    ⟨fun x hx => ok x (le x hx), fun s fit => h.2 s (fun x hx => fit x (sub x hx))⟩)

theorem minimal_conflict :
    (∀ Q, Weaker Q P → ¬ (∀ s, ¬ Fits holds Q s)) ↔
      ∀ l, P l → ¬ (∀ s, ¬ Fits holds (Drop P l) s) :=
  single_deletion (fun Q => ∀ s, ¬ Fits holds Q s)
    (fun _ _ sub _ impossible s fit => impossible s (fun x hx => fit x (sub x hx)))

/- A conditional positive result for the two opposite orientations.
   The relation records earlier-or-tied. No assumption selects which
   direction conveys justification. -/
variable {I : Type u} {R : I → I → Prop} {J : I → Prop}
def Up (R : I → I → Prop) (J : I → Prop) := ∀ x y, R x y → J y → J x
def SingleTier (R : I → I → Prop) (J : I → Prop) := ∀ x y, J x → J y → R x y

theorem first_iff (has : ∃ i, J i) (total : ∀ i j, R i j ∨ R j i)
    (trans : ∀ i j k, R i j → R j k → R i k) :
    Up R J ∧ SingleTier R J ↔ ∀ i, J i ↔ ∀ j, R i j := by
  constructor
  · rintro ⟨up,tier⟩ i
    constructor
    · intro accept j
      rcases total i j with earlier | later
      · exact earlier
      · exact tier i j accept (up j i later accept)
    · intro top
      obtain ⟨k,h⟩ := has
      exact up i k (top k) h
  · intro first
    exact ⟨fun i j le h => (first i).mpr (fun k => trans i j k le ((first j).mp h k)),
      fun i j h _ => (first i).mp h j⟩

theorem last_iff (has : ∃ i, J i) (total : ∀ i j, R i j ∨ R j i)
    (trans : ∀ i j k, R i j → R j k → R i k) :
    Up (fun x y => R y x) J ∧ SingleTier R J ↔ ∀ i, J i ↔ ∀ j, R j i := by
  have eq := first_iff (R := fun x y => R y x) has (fun i j => total j i)
    (fun i j k ij jk => trans k j i jk ij)
  exact Iff.trans
    ⟨fun h => ⟨h.1,fun i j a b => h.2 j i b a⟩,
     fun h => ⟨h.1,fun i j a b => h.2 j i b a⟩⟩ eq

theorem both_directions (has : ∃ i, J i) (total : ∀ i j, R i j ∨ R j i)
    (up : Up R J) (down : Up (fun x y => R y x) J) : ∀ x, J x := by
  obtain ⟨i,h⟩ := has
  intro x
  exact (total x i).elim (fun e => up x i e h) (fun e => down x i e h)

end CriteriaPrinciples
