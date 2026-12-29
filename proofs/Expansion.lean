import Std

/- The two measurement stages are composed here. 'old' can be any profile
   (for example, the function of responses on the visited handles).
   Keep old observations fixed and remove raw coordinates one at a time. -/
namespace Expansion

variable {W B I V : Type} (old : W → B) (raw : W → I → V)

def Match (keep : I → Prop) (x y : W) :=
  old x = old y ∧ ∀ i, keep i → raw x i = raw y i

def Drop (keep : I → Prop) (i : I) : I → Prop := fun j => keep j ∧ j ≠ i

def Essential (keep : I → Prop) (i : I) :=
  ∃ x y, Match old raw (Drop keep i) x y ∧ raw x i ≠ raw y i

-- The step condition is the empty result of an exhaustive pair search.
inductive Reduced : (I → Prop) → Prop where
  | full : Reduced (fun _ => True)
  | drop {keep i} : Reduced keep → keep i → ¬ Essential old raw keep i →
      Reduced (Drop keep i)

theorem preserves {keep : I → Prop} (r : Reduced old raw keep) (x y : W) :
    Match old raw keep x y ↔ old x = old y ∧ raw x = raw y := by
  induction r with
  | full =>
    constructor
    · intro h
      exact ⟨h.1, funext (fun i => h.2 i trivial)⟩
    · rintro ⟨a,b⟩
      exact ⟨a, fun i _ => congrFun b i⟩
  | @drop keep i _ _ safe ih =>
    constructor
    · intro h
      apply ih.mp
      refine ⟨h.1, ?_⟩
      intro j hj
      by_cases e : j = i
      · subst j
        exact Classical.byContradiction (fun ne => safe ⟨x,y,h,ne⟩)
      · exact h.2 j ⟨hj,e⟩
    · rintro ⟨a,b⟩
      exact ⟨a, fun j _ => congrFun b j⟩

-- A retained offset's witness survives any subsequent deletions of
-- other offsets. Only one pass is necessary.
theorem persists {keep smaller : I → Prop} {i : I}
    (necessary : Essential old raw keep i) (subset : ∀ j, smaller j → keep j) :
    Essential old raw smaller i := by
  obtain ⟨x,y,h,d⟩ := necessary
  exact ⟨x,y,⟨h.1,fun j hj => h.2 j ⟨subset j hj.1,hj.2⟩⟩,d⟩

-- This quantification includes every predicate, even predicates
-- that were never specified or used to select the measurements.
theorem all_questions {keep : I → Prop} (r : Reduced old raw keep) :
    (∀ q : W → Prop, ∀ x y, Match old raw keep x y → (q x ↔ q y)) ↔
    (∀ x y, old x = old y → raw x = raw y → x = y) := by
  constructor
  · intro all x y a b
    exact (all (fun w => x = w) x y ((preserves old raw r x y).mpr ⟨a,b⟩)).mp rfl
  · intro separates q x y h
    obtain ⟨a,b⟩ := (preserves old raw r x y).mp h
    exact (separates x y a b) ▸ Iff.rfl

-- If k cases collapse under old measurements, any new evidence
-- that separates all cases must realise at least k different values.
theorem extra_capacity {A J : Type} (extra : W → A)
    (separates : ∀ x y, old x = old y → extra x = extra y → x = y)
    (cases : J → W) (distinct : ∀ i j, cases i = cases j → i = j)
    (tied : ∀ i j, old (cases i) = old (cases j)) :
    ∃ encode : J → A, ∀ i j, encode i = encode j → i = j := by
  exact ⟨fun i => extra (cases i), fun i j eq =>
    distinct i j (separates _ _ (tied i j) eq)⟩

-- An independent encoding of the four-bit example. Coordinates are
-- zero-based. Old readings expose the three least significant bits.
def linked (x : Fin 16) := x.val % 8
def frame (x : Fin 16) (j : Fin 4) : Nat :=
  if j.val = 0 then x.val % 2 else if j.val = 2 then x.val / 8 else 0

theorem trial :
    linked 0 = linked 8 ∧ frame 0 2 ≠ frame 8 2 ∧
    (∀ x y, linked x = linked y → frame x 2 = frame y 2 → x = y) ∧
    (∀ x y j, linked x = linked y → j ≠ (2 : Fin 4) → frame x j = frame y j) := by
  decide

end Expansion
