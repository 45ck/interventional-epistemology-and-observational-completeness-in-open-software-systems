import Std

/- One binary relation, no constants or equality in the object language.
   Allowed sets of four-bit rows represent all Boolean matrices in x,y.
   The surrounding proof may compare values and use Boolean case splits. -/
namespace DistinctionLaws

structure Row where
  a : Bool
  f : Bool
  g : Bool
  b : Bool

def rev (r : Row) : Row := ⟨r.b, r.g, r.f, r.a⟩

abbrev Law := Row → Prop
abbrev Graph (X : Type) := X → X → Bool
variable {X : Type} {L : Law}

def row (r : Graph X) (x y : X) : Row := ⟨r x x, r x y, r y x, r y y⟩
def Models (L : Law) (r : Graph X) := ∀ x, ∃ y, L (row r x y)
def Has (L : Law) (X : Type) := ∃ r : Graph X, Models L r

def Uniform (L : Law) := ∃ b, L ⟨b,b,b,b⟩
def Reciprocal (L : Law) := ∃ t, L t ∧ L (rev t)
def SameLoop (L : Law) := ∃ a f g, L ⟨a,f,g,a⟩
def Return (L : Law) := ∃ a f g b u v, L ⟨a,f,g,b⟩ ∧ L ⟨b,u,v,a⟩

theorem singleton_iff : Has L Unit ↔ Uniform L := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨⟨⟩, ok⟩ := h ()
    exact ⟨r () (), ok⟩
  · rintro ⟨b, h⟩
    exact ⟨fun _ _ => b, fun x => ⟨x,h⟩⟩

theorem no_uniform_forces (x : X) (r : Graph X) (h : Models L r) (no : ¬ Uniform L) :
    ∃ y, x ≠ y := by
  obtain ⟨y, ok⟩ := h x
  exact ⟨y, fun e => no ⟨r x x, e.symm ▸ ok⟩⟩

theorem uniform_any (h : Uniform L) : Has L X := by
  obtain ⟨b, ok⟩ := h
  exact ⟨fun _ _ => b, fun x => ⟨x,ok⟩⟩

theorem reciprocal_iff : Has L Bool ↔ Reciprocal L := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨x, hx⟩ := h false
    obtain ⟨y, hy⟩ := h true
    cases x
    · exact ⟨row r false false,hx,hx⟩
    cases y
    · exact ⟨row r false true,hx,hy⟩
    · exact ⟨row r true true,hy,hy⟩
  · rintro ⟨t, h, k⟩
    let r : Graph Bool := fun x y =>
      if x then (if y then t.b else t.g) else (if y then t.f else t.a)
    refine ⟨r, ?_⟩
    intro x
    cases x
    · exact ⟨true, h⟩
    · exact ⟨false, k⟩

inductive Three | a | b | c
inductive Four | a | b | c | d

theorem triangle (h : SameLoop L) : Has L Three := by
  obtain ⟨a, f, g, ok⟩ := h
  let r : Graph Three
    | .a, .b | .b, .c | .c, .a => f
    | .b, .a | .c, .b | .a, .c => g
    | _, _ => a
  refine ⟨r, ?_⟩
  intro x
  cases x
  · exact ⟨.b,ok⟩
  · exact ⟨.c,ok⟩
  · exact ⟨.a,ok⟩

theorem square (h : Return L) : Has L Four := by
  obtain ⟨a, f, g, b, u, v, h, k⟩ := h
  let r : Graph Four
    | .a, .a | .c, .c => a
    | .b, .b | .d, .d => b
    | .a, .b | .c, .d => f
    | .b, .a | .d, .c => g
    | .b, .c | .d, .a => u
    | .c, .b | .a, .d => v
    | _, _ => false
  refine ⟨r, ?_⟩
  intro x
  cases x
  · exact ⟨.b,h⟩
  · exact ⟨.c,k⟩
  · exact ⟨.d,h⟩
  · exact ⟨.a,k⟩

private theorem two_values (a b c : Bool) (ab : a ≠ b) (bc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact (ab rfl).elim | exact (bc rfl).elim

private theorem loop_row (r : Graph X) (x y : X) (ok : L (row r x y))
    (e : r x x = r y y) : SameLoop L := by
  unfold row at ok
  rw [← e] at ok
  exact ⟨_,_,_,ok⟩

/-- Any two successive witnesses either include a same-colour edge
    or already give a way out and back between the two loop colours. -/
theorem walk (x : X) (r : Graph X) (h : Models L r) : SameLoop L ∨ Return L := by
  obtain ⟨y, xy⟩ := h x
  obtain ⟨z, yz⟩ := h y
  by_cases e : r x x = r y y
  · exact .inl (loop_row r x y xy e)
  by_cases d : r y y = r z z
  · exact .inl (loop_row r y z yz d)
  unfold row at yz
  rw [← two_values _ _ _ e d] at yz
  exact .inr ⟨_,_,_,_,_,_,xy,yz⟩

theorem small_model_iff :
    (∃ (X : Type) (_ : X), Has L X) ↔ SameLoop L ∨ Return L := by
  constructor
  · rintro ⟨_, x, r, ok⟩
    exact walk x r ok
  · rintro (h|h)
    · exact ⟨Three, .a, triangle h⟩
    · exact ⟨Four, .a, square h⟩

private theorem repeat_three (x y z w : Three) :
    x = y ∨ y = z ∨ z = w ∨ x = z ∨ y = w ∨ x = w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp

/-- Three elements cannot support a strictly alternating walk
    without some consecutive witnesses reversing one another. -/
theorem three_bound (h : Has L Three) : SameLoop L ∨ Reciprocal L := by
  obtain ⟨r, ok⟩ := h
  let x := Three.a
  obtain ⟨y, xy⟩ := ok x
  obtain ⟨z, yz⟩ := ok y
  obtain ⟨w, zw⟩ := ok z
  by_cases e : r x x = r y y
  · exact .inl (loop_row r _ _ xy e)
  by_cases d : r y y = r z z
  · exact .inl (loop_row r _ _ yz d)
  by_cases f : r z z = r w w
  · exact .inl (loop_row r _ _ zw f)
  rcases repeat_three x y z w with t | t | t | t | t | t
  · exact (e (congrArg (fun t => r t t) t)).elim
  · exact (d (congrArg (fun t => r t t) t)).elim
  · exact (f (congrArg (fun t => r t t) t)).elim
  · rw [← t] at yz
    exact .inr ⟨row r x y, xy, yz⟩
  · rw [← t] at zw
    exact .inr ⟨row r y z, yz, zw⟩
  · exact (f ((two_values _ _ _ e d).symm.trans (congrArg (fun t => r t t) t))).elim

/-- Pull back a graph along a surjection. A tag ignored by every
    relation permits duplicates without changing the sentence. -/
theorem duplicate (r : Graph X) (h : Models L r) :
    Models L (fun p q : X × Bool => r p.1 q.1) :=
  fun p => by
    obtain ⟨y, ok⟩ := h p.1
    exact ⟨(y,false),ok⟩

theorem nontrivial_possible (x : X) (r : Graph X) (h : Models L r) :
    ∃ (Y : Type) (s : Graph Y) (a b : Y), Models L s ∧ a ≠ b ∧
      (∀ y, s a y = s b y ∧ s y a = s y b) := by
  exact ⟨X × Bool, fun p q => r p.1 q.1, (x,false), (x,true), duplicate r h,
    fun e => Bool.false_ne_true (congrArg Prod.snd e), fun _ => ⟨rfl,rfl⟩⟩

/-- The complete sequence of size thresholds. Empty carriers are excluded. -/
theorem at_most_three : (Has L Unit ∨ Has L Bool ∨ Has L Three) ↔
    Reciprocal L ∨ SameLoop L := by
  constructor
  · rintro (h|h|h)
    · exact .inl (reciprocal_iff.mp (uniform_any (singleton_iff.mp h)))
    · exact .inl (reciprocal_iff.mp h)
    · exact Or.symm (three_bound h)
  · rintro (h|h)
    · exact .inr (.inl (reciprocal_iff.mpr h))
    · exact .inr (.inr (triangle h))

theorem at_most_four : (∃ (X : Type) (_ : X), Has L X) ↔ Has L Three ∨ Has L Four := by
  constructor
  · intro h
    exact (small_model_iff.mp h).imp triangle square
  · rintro (h|h)
    · exact ⟨Three, .a, h⟩
    · exact ⟨Four, .a, h⟩

/-- The two rows with codes 8 and 3, low bit first. -/
def alternating : Law := fun t =>
  t = ⟨false,false,false,true⟩ ∨ t = ⟨true,true,false,false⟩

theorem sharp : Has alternating Four ∧
    ¬ (Has alternating Unit ∨ Has alternating Bool ∨ Has alternating Three) := by
  constructor
  · exact square ⟨false,false,false,true,true,false,.inl rfl,.inr rfl⟩
  · intro bad
    rcases at_most_three.mp bad with ⟨t, ht, hr⟩ | ⟨a, f, g, h⟩
    · rcases ht with rfl | rfl <;> simp [alternating, rev] at hr
    · cases a <;> simp [alternating] at h

end DistinctionLaws
