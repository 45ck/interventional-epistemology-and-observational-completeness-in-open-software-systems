import Std

/- A coordinate has its own update under each action. The action is
   shared. We do not presume that every pair of component updates can be
   commanded independently, or that the output splits into components. -/
namespace Coordinates

variable {S A X Y : Type}

def Onto (f : S → X) := ∀ x, ∃ s, f s = x

def Stable (step : S → A → S) (f : S → X) :=
  ∀ s t, f s = f t → ∀ a, f (step s a) = f (step t a)

def Tracks (step : S → A → S) (f : S → X) (next : X → A → X) :=
  ∀ s a, f (step s a) = next (f s) a

-- Equal labels must give equal next labels. Surjectivity makes the
-- induced rule total and unique, with no unused labels to guess about.
theorem coordinate_iff (step : S → A → S) {f : S → X} (full : Onto f) :
    Stable step f ↔ ∃ next, Tracks step f next := by
  constructor
  · intro h
    let pick := fun x => Classical.choose (full x)
    refine ⟨fun x a => f (step (pick x) a), ?_⟩
    intro s a
    exact h s (pick (f s)) (Classical.choose_spec (full (f s))).symm a
  · rintro ⟨next, tracks⟩ s t eq a
    rw [tracks, tracks, eq]

theorem unique_update {step : S → A → S} {f : S → X} (full : Onto f)
    {g h : X → A → X} (left : Tracks step f g) (right : Tracks step f h) : g = h := by
  funext x a
  obtain ⟨s, rfl⟩ := full x
  exact (left s a).symm.trans (right s a)

theorem tracks_words {step : S → A → S} {f : S → X} {next : X → A → X}
    (h : Tracks step f next) (w : List A) (s : S) :
    f (w.foldl step s) = w.foldl next (f s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [List.foldl_cons, ih, h s a]

def Separates (f : S → X) (g : S → Y) :=
  ∀ s t, f s = f t → g s = g t → s = t

def FullGrid (f : S → X) (g : S → Y) :=
  ∀ x y, ∃ s, f s = x ∧ g s = y

def Reversible (f : S → X) (g : S → Y) (decode : X → Y → S) :=
  (∀ s, decode (f s) (g s) = s) ∧
  (∀ x y, f (decode x y) = x ∧ g (decode x y) = y)

-- This characterisation makes no finiteness or two-bit assumption.
theorem product_iff (step : S → A → S) (f : S → X) (g : S → Y)
    (fx : Onto f) (gy : Onto g) :
    (Stable step f ∧ Stable step g ∧ Separates f g ∧ FullGrid f g) ↔
    (∃ dx dy decode, Tracks step f dx ∧ Tracks step g dy ∧ Reversible f g decode) := by
  rw [coordinate_iff step fx, coordinate_iff step gy]
  constructor
  · rintro ⟨⟨dx, hx⟩, ⟨dy, hy⟩, inj, surj⟩
    let decode := fun x y => Classical.choose (surj x y)
    have right : ∀ x y, f (decode x y) = x ∧ g (decode x y) = y :=
      fun x y => Classical.choose_spec (surj x y)
    refine ⟨dx,dy,decode,hx,hy,?_,right⟩
    intro s
    exact inj _ _ (right _ _).1 (right _ _).2
  · rintro ⟨dx,dy,decode,hx,hy,left,right⟩
    refine ⟨⟨dx,hx⟩, ⟨dy,hy⟩, ?_, fun x y => ⟨decode x y, right x y⟩⟩
    intro s t ex ey
    have h : decode (f s) (g s) = decode (f t) (g t) := by rw [ex,ey]
    rwa [left, left] at h

-- Each nontrivial binary coordinate can be named so that reset is
-- false. Only its labels at the other three states remain to choose.
abbrev Square := Bool × Bool
def toggle (s : Square) (a : Bool) : Square :=
  if a then (s.1, !s.2) else (!s.1, s.2)

def label (a b c : Bool) (s : Square) : Bool :=
  if s.1 then (if s.2 then c else a) else (if s.2 then b else false)

theorem normal_form (f : Square → Bool) (start : f (false,false) = false) :
    f = label (f (true,false)) (f (false,true)) (f (true,true)) := by
  funext s
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> simp [label,start]

-- These equality cases exhaust every assignment of the three other
-- labels. Test stability by checking all four states and both actions.
theorem binary_factors (a b c : Bool) :
    (Stable toggle (label a b c) ∧ (a = true ∨ b = true ∨ c = true)) ↔
      ((a,b,c) = (true,false,true) ∨ (a,b,c) = (false,true,true) ∨
       (a,b,c) = (true,true,false)) := by
  simp only [Stable, Prod.forall]
  cases a <;> cases b <;> cases c <;> decide

theorem three_grids :
    let p := label true false true
    let q := label false true true
    let r := label true true false
    (Separates p q ∧ FullGrid p q) ∧
    (Separates p r ∧ FullGrid p r) ∧
    (Separates q r ∧ FullGrid q r) := by
  simp only [Separates, FullGrid, Prod.forall, Prod.exists]
  decide

-- Assign a cost to an elementary action changing both coordinates.
-- This is additional structure, not implied by future equivalence.
def Single (step : Square → Bool → Square) (f g : Square → Bool) :=
  ∀ s a, f (step s a) = f s ∨ g (step s a) = g s

def coupled (s : Square) (a : Bool) : Square :=
  if a then (!s.1, !s.2) else (!s.1, s.2)

theorem locality_depends_on_buttons :
    let p := label true false true
    let q := label false true true
    let r := label true true false
    (Single toggle p q ∧ ¬ Single toggle p r ∧ ¬ Single toggle q r) ∧
    (¬ Single coupled p q ∧ ¬ Single coupled p r ∧ Single coupled q r) := by
  simp only [Single, Prod.forall]
  decide

def recode (s : Square) : Square := (xor s.1 s.2, s.2)
def lamp (s : Square) := !s.1 && !s.2

theorem change_of_coordinates (s : Square) (a : Bool) :
    recode (toggle s a) = coupled (recode s) a ∧ lamp (recode s) = lamp s := by
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> decide

theorem equivalent_readings (w : List Bool) :
    lamp (w.foldl toggle (false,false)) = lamp (w.foldl coupled (false,false)) := by
  have shift (u : List Bool) (s : Square) :
      recode (u.foldl toggle s) = u.foldl coupled (recode s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih =>
      simp only [List.foldl_cons, ih, (change_of_coordinates s a).1]
  have h := (change_of_coordinates (w.foldl toggle (false,false)) false).2
  rw [shift] at h
  exact h.symm

theorem hidden_bit_differs :
    [true].foldl toggle (false,false) ≠ [true].foldl coupled (false,false) := by
  decide

end Coordinates
