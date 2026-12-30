import Std

/- A local truth test for an operator F. The distinguished claim l says
   that F issues only true outputs on the current complete valuation.
   This is a chosen interpretation of l inside a larger logic. -/
namespace JustificationReflection

universe u
variable {C : Type u}
abbrev Val (C : Type u) := C → Prop
abbrev Op (C : Type u) := Val C → Val C
def Sub (s t : Val C) := ∀ x, s x → t x
def Mono (F : Op C) := ∀ {s t}, Sub s t → Sub (F s) (F t)
def Good (F : Op C) (t : Val C) := Sub (F t) t
def Ground (F : Op C) (x : C) := ∀ t, Good F t → t x
def With (l : C) (b : Val C) : Val C := fun x => b x ∨ x = l
def Completes (F : Op C) (l : C) (b : Val C) (a : Bool) :=
  a = true ↔ Good F (if a then With l b else b)
def UniqueYes (F : Op C) (l : C) (b : Val C) :=
  Completes F l b true ∧ ¬ Completes F l b false

variable {F : Op C} {l : C} {b : Val C}

theorem yes_iff : Completes F l b true ↔ Good F (With l b) :=
  ⟨fun h => h.mp rfl, fun g => ⟨fun _ => g, fun _ => rfl⟩⟩

theorem no_iff : Completes F l b false ↔ ¬ Good F b :=
  ⟨fun h g => Bool.noConfusion (h.mpr g), fun ng =>
    ⟨fun h => Bool.noConfusion h, fun g => (ng g).elim⟩⟩

theorem unique_iff : UniqueYes F l b ↔ Good F (With l b) ∧ ¬¬ Good F b :=
  ⟨fun h => ⟨yes_iff.mp h.1, fun n => h.2 (no_iff.mpr n)⟩,
   fun h => ⟨yes_iff.mpr h.1, fun n => h.2 (no_iff.mp n)⟩⟩

theorem decidable_unique_iff [Decidable (Good F b)] :
    UniqueYes F l b ↔ Good F (With l b) ∧ Good F b := by
  refine unique_iff.trans ?_
  exact ⟨fun h => ⟨h.1, Decidable.byContradiction h.2⟩, fun h => ⟨h.1, fun n => n h.2⟩⟩

/-- No finiteness or excluded middle is needed. For a monotone operator
    Ground is exactly the least fixed point (JustificationFixed.lean). -/
theorem grounded_admits_denial (absent : ¬ b l) (g : Ground F l) :
    Completes F l b false :=
  no_iff.mpr (fun ok => absent (g b ok))

theorem unique_excludes_ground (absent : ¬ b l) (h : UniqueYes F l b) :
    ¬ Ground F l :=
  fun g => h.2 (grounded_admits_denial absent g)

/-- Even a finite derivation from extra premises cannot establish l if
    those premises all hold on a base admitting only a true completion. -/
inductive Derives (F : Op C) (start : Val C) : C → Prop where
  | premise {x} : start x → Derives F start x
  | step {s : Val C} {x} : (∀ y, s y → Derives F start y) → F s x → Derives F start x

theorem derivation_sound {s : Val C} {x : C} (m : Mono F) (start : Sub s b)
    (ok : Good F b) (d : Derives F s x) : b x := by
  induction d with
  | premise h => exact start _ h
  | step _ h ih => exact ok _ (m ih _ h)

theorem unique_excludes_derivation {s : Val C} (m : Mono F) (start : Sub s b)
    (absent : ¬ b l) (h : UniqueYes F l b) : ¬ Derives F s l :=
  fun d => h.2 (no_iff.mpr (fun ok => absent (derivation_sound m start ok d)))

/- Synthesis. Worlds may contain an arbitrary collection of valuations.
   Take the intersection of all admissible extensions of an input.
   No chosen enumeration or finiteness hypothesis is needed here. -/
def Envelope (worlds : Val C → Prop) (s : Val C) : Val C :=
  fun x => ∀ t, worlds t → Sub s t → t x

variable {W : Val C → Prop}

theorem envelope_mono : Mono (Envelope W) :=
  fun {_ _} sub _ h t ht st => h t ht (fun i hi => st i (sub i hi))

theorem envelope_good (w : W b) : Good (Envelope W) b :=
  fun _ h => h b w (fun _ a => a)

theorem envelope_iff (m : Mono F) :
    (∀ t, W t → Good F t) ↔ ∀ s, Sub (F s) (Envelope W s) :=
  ⟨fun good _ x hx t ht st => good t ht x (m st x hx),
   fun bound t ht x hx => envelope_good ht x (bound t x hx)⟩

theorem envelope_ground_iff (x : C) :
    Ground (Envelope W) x ↔ ∀ t, W t → t x := by
  constructor
  · exact fun g t ht => g t (envelope_good ht)
  · exact fun all t good => good x (fun u hu _ => all u hu)

def Both (B : Val C → Prop) (l : C) (t : Val C) :=
  B t ∨ ∃ s, B s ∧ t = With l s

theorem synthesis_iff {B : Val C → Prop} (m : Mono F)
    (test : ∀ b, B b → Decidable (Good F b)) :
    (∀ b, B b → UniqueYes F l b) ↔ ∀ s, Sub (F s) (Envelope (Both B l) s) := by
  refine Iff.trans ?_ (envelope_iff m)
  constructor
  · intro yes t h
    rcases h with base | ⟨s, hs, rfl⟩
    · letI := test t base
      exact (decidable_unique_iff.mp (yes t base)).2
    · exact yes_iff.mp (yes s hs).1
  · intro good t ht
    exact unique_iff.mpr ⟨good _ (.inr ⟨t,ht,rfl⟩), fun n => n (good t (.inl ht))⟩

theorem envelope_unique {B : Val C → Prop} (hb : B b) :
    UniqueYes (Envelope (Both B l)) l b :=
  unique_iff.mpr ⟨envelope_good (.inr ⟨b,hb,rfl⟩), fun n => n (envelope_good (.inl hb))⟩

/- Four claims. On arbitrary frames with possibly empty domains the
   only restriction on complete, unreflected valuations is D implies E.
   Here we characterize its consequences. -/
inductive Role where
  | E | D | L | P
open Role

def Allowed (t : Val Role) := t D → t E
def Close (s : Val Role) : Val Role := fun x => s x ∨ (x = E ∧ s D)

/-- X is the domain here, Y the domain at the sole accessible world.
    Their sizes can be zero. The reliability bit is tested separately. -/
def Realizes (t : Val Role) (X Y : Type) :=
  (t E ↔ Nonempty X) ∧ (t D ↔ ∃ x y : X, x ≠ y) ∧ (t P ↔ Nonempty Y)

theorem realizable_iff (t : Val Role) : (∃ X Y, Realizes t X Y) ↔ Allowed t := by
  constructor
  · rintro ⟨X, Y, h, k, _⟩ d
    obtain ⟨x, _, _⟩ := k.mp d
    exact h.mpr ⟨x⟩
  · intro w
    let X := {i : Bool // t E ∧ (i = false ∨ t D)}
    refine ⟨X, PLift (t P), ⟨fun e => ⟨⟨false,e,.inl rfl⟩⟩, fun ⟨x⟩ => x.property.1⟩,
      ⟨?_,?_⟩, ⟨fun p => ⟨⟨p⟩⟩, fun ⟨p⟩ => p.down⟩⟩
    · intro d
      refine ⟨⟨false,w d,.inl rfl⟩, ⟨true,w d,.inr d⟩, fun eq => ?_⟩
      exact Bool.noConfusion (congrArg Subtype.val eq)
    · rintro ⟨x,y,neq⟩
      rcases x.property.2 with hx | d
      · rcases y.property.2 with hy | d
        · exact (neq (Subtype.ext (hx.trans hy.symm))).elim
        · exact d
      · exact d

theorem exact_four (s : Val Role) (x : Role) : Envelope Allowed s x ↔ Close s x := by
  constructor
  · intro h
    apply h (Close s) _ (fun _ a => .inl a)
    rintro (d | ⟨bad,_⟩)
    · exact .inr ⟨rfl,d⟩
    · cases bad
  · rintro (a | ⟨rfl,d⟩) t w inc
    · exact inc _ a
    · exact w (inc _ d)

theorem none_grounded (x : Role) : ¬ Ground (Envelope Allowed) x :=
  fun g => g (fun _ => False) (envelope_good (fun d => d))

/-- Asserting reliability without a premise admits BOTH answers. -/
def Award (l : C) : Op C := fun _ x => x = l

theorem both_answers (absent : ¬ b l) :
    Completes (Award l) l b true ∧ Completes (Award l) l b false :=
  ⟨yes_iff.mpr (fun _ e => .inr e), no_iff.mpr (fun g => absent (g l rfl))⟩

/-- The rule L implies E can make a false conclusion seem unavoidable
    by eliminating every base without E. -/
def Trust : Op Role := fun t x => t L ∧ x = E

theorem selection_trap (t : Val Role) (absent : ¬ t L) :
    (∃ a, Completes Trust L t a) ↔ t E := by
  have low : Good Trust t := fun _ h => (absent h.1).elim
  constructor
  · rintro ⟨a,h⟩
    cases a with
    | false => exact (no_iff.mp h low).elim
    | true =>
      rcases yes_iff.mp h E ⟨.inr rfl,rfl⟩ with e | bad
      · exact e
      · cases bad
  · intro he
    refine ⟨true,yes_iff.mpr ?_⟩
    rintro x ⟨_,rfl⟩
    exact .inl he

end JustificationReflection
