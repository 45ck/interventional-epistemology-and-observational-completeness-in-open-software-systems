import Std

/- A frame maps opaque coordinate indices to readings. Instantiate I with
   Fin n for n positions, or any type for which positions make sense.
   W may be a finite validation corpus or a larger stipulated family.
   The theorems do not infer what happens outside W. -/
namespace Frames

variable {I V W Y : Type}

def Agree (frame : W → I → V) (keep : I → Prop) (x y : W) : Prop :=
  ∀ i, keep i → frame x i = frame y i

def Determines (frame : W → I → V) (keep : I → Prop) (goal : W → Y) : Prop :=
  ∀ x y, Agree frame keep x y → goal x = goal y

def Hits (frame : W → I → V) (keep : I → Prop) (goal : W → Y) : Prop :=
  ∀ x y, goal x ≠ goal y → ∃ i, keep i ∧ frame x i ≠ frame y i

-- Each pair requiring different answers contributes one set of coordinates
-- on which its readings differ. The selection must hit every such set.
theorem determines_iff_hits (frame : W → I → V) (keep : I → Prop) (goal : W → Y) :
    Determines frame keep goal ↔ Hits frame keep goal := by
  constructor
  · intro enough x y apart
    apply Classical.byContradiction
    intro missed
    apply apart
    apply enough x y
    intro i selected
    apply Classical.byContradiction
    intro different
    exact missed ⟨i,selected,different⟩
  · intro hits x y same
    apply Classical.byContradiction
    intro apart
    obtain ⟨i,selected,different⟩ := hits x y apart
    exact different (same i selected)

theorem full_frame_iff_hits (frame : W → I → V) (keep : I → Prop) :
    (∀ x y, Agree frame keep x y → frame x = frame y) ↔
      ∀ x y, frame x ≠ frame y → ∃ i, keep i ∧ frame x i ≠ frame y i :=
  determines_iff_hits frame keep frame

def project (frame : W → I → V) (keep : I → Prop) (x : W) :
    {i // keep i} → V := fun i => frame x i.val

-- Realised projections determine a unique answer. The sample only supplies
-- a default on projections that no world produces. This proof uses choice.
theorem decoder_iff (frame : W → I → V) (keep : I → Prop) (goal : W → Y)
    (sample : W) :
    (∃ decode : ({i // keep i} → V) → Y, ∀ x, decode (project frame keep x) = goal x)
      ↔ Determines frame keep goal := by
  classical
  constructor
  · rintro ⟨decode,correct⟩ x y same
    have e : project frame keep x = project frame keep y :=
      funext (fun i => same i.val i.property)
    rw [← correct x, ← correct y, e]
  · intro enough
    refine ⟨fun v => if h : ∃ y, project frame keep y = v then goal (Classical.choose h)
                      else goal sample, ?_⟩
    intro x
    have existsCase : ∃ y, project frame keep y = project frame keep x := ⟨x,rfl⟩
    dsimp only
    rw [dif_pos existsCase]
    apply enough
    intro i selected
    exact congrFun (Classical.choose_spec existsCase) ⟨i,selected⟩

def removeOne (keep : I → Prop) (i : I) : I → Prop := fun j => keep j ∧ j ≠ i

-- An indispensable reading has two witnesses differing in their answers
-- but agreeing on every other retained reading.
theorem deletion_iff (frame : W → I → V) (keep : I → Prop) (goal : W → Y)
    (enough : Determines frame keep goal) (i : I) :
    ¬ Determines frame (removeOne keep i) goal ↔
    ∃ x y, goal x ≠ goal y ∧ keep i ∧ frame x i ≠ frame y i ∧
      Agree frame (removeOne keep i) x y := by
  constructor
  · intro lost
    apply Classical.byContradiction
    intro absent
    apply lost
    intro x y same
    apply Classical.byContradiction
    intro apart
    obtain ⟨j,chosen,different⟩ :=
      (determines_iff_hits frame keep goal).mp enough x y apart
    by_cases eq : j = i
    · subst j
      exact absent ⟨x,y,apart,chosen,different,same⟩
    · exact different (same j ⟨chosen,eq⟩)
  · rintro ⟨x,y,apart,_,_,same⟩ reduced
    exact apart (reduced x y same)

-- Inclusion minimality does not imply minimum size among all alternative sets.
def Minimal (frame : W → I → V) (keep : I → Prop) (goal : W → Y) : Prop :=
  Determines frame keep goal ∧
    ∀ other : I → Prop, (∀ i, other i → keep i) → Determines frame other goal →
      ∀ i, keep i → other i

theorem minimal_iff (frame : W → I → V) (keep : I → Prop) (goal : W → Y) :
    Minimal frame keep goal ↔
    Determines frame keep goal ∧ ∀ i, keep i → ¬ Determines frame (removeOne keep i) goal := by
  constructor
  · rintro ⟨enough,minimal⟩
    refine ⟨enough, ?_⟩
    intro i selected smaller
    have bad := minimal (removeOne keep i) (fun _ h => h.1) smaller i selected
    exact bad.2 rfl
  · rintro ⟨enough,necessary⟩
    refine ⟨enough, ?_⟩
    intro other subset smaller i selected
    apply Classical.byContradiction
    intro missing
    apply necessary i selected
    intro x y same
    apply smaller x y
    intro j chosen
    have ne : j ≠ i := fun e => missing (e ▸ chosen)
    exact same j ⟨subset j chosen,ne⟩

-- On the unrestricted Boolean cube, each coordinate can vary by itself.
-- Any strict deletion loses a distinction, including an unnamed coordinate.
theorem cube_iff (keep : I → Prop) :
    Determines (fun x : I → Bool => x) keep (fun x => x) ↔ ∀ i, keep i := by
  classical
  constructor
  · intro enough i
    apply Classical.byContradiction
    intro missing
    let x := fun _ : I => false
    let y := fun j : I => decide (j = i)
    have same : Agree (fun f : I → Bool => f) keep x y := by
      intro j selected
      have ne : j ≠ i := fun e => missing (e ▸ selected)
      exact (decide_eq_false ne).symm
    have eq : x = y := enough x y same
    have atIndex := congrFun eq i
    simp [x,y] at atIndex
  · intro all x y same
    exact funext (fun i => same i (all i))

-- Two-bit parity is determined by the pair. Neither single reading suffices.
def bits (x : Bool × Bool) (i : Bool) : Bool := if i then x.2 else x.1
def parity (x : Bool × Bool) : Bool := xor x.1 x.2

theorem parity_iff (keep : Bool → Prop) :
    Determines bits keep parity ↔ keep false ∧ keep true := by
  constructor
  · intro enough
    constructor
    · apply Classical.byContradiction
      intro missing
      have eq := enough (false,false) (true,false) (by
        intro i selected
        cases i
        · exact False.elim (missing selected)
        · rfl)
      exact (by decide : false ≠ true) eq
    · apply Classical.byContradiction
      intro missing
      have eq := enough (false,false) (false,true) (by
        intro i selected
        cases i
        · rfl
        · exact False.elim (missing selected))
      exact (by decide : false ≠ true) eq
  · rintro ⟨left,right⟩ x y same
    have pair : x = y := Prod.ext (same false left) (same true right)
    exact congrArg parity pair

-- For each index in a proposed solution, supply one target-changing pair.
-- If no coordinate can separate two of these pairs, every competing
-- solution must have at least as many readings. The injection expresses
-- the size bound without imposing an ordering or knowing all coordinates.
theorem packing_bound (frame : W → I → V) (goal : W → Y) (keep : I → Prop)
    (left right : {i // keep i} → W)
    (different : ∀ i, goal (left i) ≠ goal (right i))
    (disjoint : ∀ i j p, frame (left i) p ≠ frame (right i) p →
                       frame (left j) p ≠ frame (right j) p → i = j)
    (other : I → Prop) (adequate : Determines frame other goal) :
    ∃ assign : {i // keep i} → {p // other p},
      ∀ i j, assign i = assign j → i = j := by
  have chooseOne (i : {i // keep i}) :
      ∃ p : {p // other p}, frame (left i) p.val ≠ frame (right i) p.val := by
    obtain ⟨p,kept,separates⟩ :=
      (determines_iff_hits frame other goal).mp adequate _ _ (different i)
    exact ⟨⟨p,kept⟩,separates⟩
  let assign := fun i => Classical.choose (chooseOne i)
  have witness (i) : frame (left i) (assign i).val ≠ frame (right i) (assign i).val :=
    Classical.choose_spec (chooseOne i)
  refine ⟨assign, ?_⟩
  intro i j same
  apply disjoint i j (assign i).val (witness i)
  rw [same]
  exact witness j

end Frames
