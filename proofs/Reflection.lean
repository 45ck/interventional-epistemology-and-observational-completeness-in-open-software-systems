import Std

/-!
# Internal reflection and external verification

The object language has its own implication and provability operator. Lean
expresses the metatheorems. In particular, `T.proves (T.box p)` and
`T.proves p` are separate judgements. Necessitation applies to theorems.

The first part assumes a fixed point only for the sentence under study.
Constructing a proof predicate and a diagonal sentence for a particular
arithmetic theory would require additional work. The second part supplies
an explicit model of the hypotheses. The last part checks the assumptions
used by proofs in a smaller calculus directly by structural recursion.
-/
namespace Reflection

universe u

/-- Implicational Hilbert logic (K and S), modus ponens, and the three
    derivability conditions. No interpretation of `bottom` is built in. -/
structure Theory (F : Type u) where
  arr : F → F → F
  bottom : F
  box : F → F
  proves : F → Prop
  k : ∀ a b, proves (arr a (arr b a))
  s : ∀ a b c, proves (arr (arr a (arr b c)) (arr (arr a b) (arr a c)))
  mp : ∀ {a b}, proves (arr a b) → proves a → proves b
  necessitate : ∀ {a}, proves a → proves (box a)
  distribute : ∀ a b, proves (arr (box (arr a b)) (arr (box a) (box b)))
  introspect : ∀ a, proves (arr (box a) (box (box a)))

namespace Theory

variable {F : Type u} (T : Theory F) {a b c p : F}

/-- Both directions of the object-language equivalence d ↔ (□d → p). -/
def FixedPoint (p : F) : Prop :=
  ∃ d, T.proves (T.arr d (T.arr (T.box d) p)) ∧
       T.proves (T.arr (T.arr (T.box d) p) d)

def Reflect (p : F) : F := T.arr (T.box p) p
def Consistent : Prop := ¬ T.proves T.bottom

theorem weaken (b : F) (ha : T.proves a) : T.proves (T.arr b a) :=
  T.mp (T.k a b) ha

theorem compose (ab : T.proves (T.arr a b)) (bc : T.proves (T.arr b c)) :
    T.proves (T.arr a c) :=
  T.mp (T.mp (T.s a b c) (T.weaken a bc)) ab

theorem precompose (c : F) (ab : T.proves (T.arr a b)) :
    T.proves (T.arr (T.arr b c) (T.arr a c)) :=
  T.mp (T.mp (T.s (T.arr b c) (T.arr a b) (T.arr a c))
    (T.compose (T.k (T.arr b c) a) (T.s a b c))) (T.weaken (T.arr b c) ab)

theorem lift_imp (ab : T.proves (T.arr a b)) :
    T.proves (T.arr (T.box a) (T.box b)) :=
  T.mp (T.distribute a b) (T.necessitate ab)

/-- The internal Löb formula □(□p → p) → □p. -/
theorem modal_loeb (fp : T.FixedPoint p) :
    T.proves (T.arr (T.box (T.Reflect p)) (T.box p)) := by
  obtain ⟨d, forward, backward⟩ := fp
  have step := T.compose (T.lift_imp forward) (T.distribute (T.box d) p)
  have boxed : T.proves (T.arr (T.box d) (T.box p)) :=
    T.mp (T.mp (T.s (T.box d) (T.box (T.box d)) (T.box p)) step)
      (T.introspect d)
  have recover : T.proves (T.arr (T.Reflect p) d) :=
    T.compose (T.precompose p boxed) backward
  exact T.compose (T.lift_imp recover) boxed

/-- Löb's rule. No consistency or external soundness premise is needed. -/
theorem loeb (fp : T.FixedPoint p) (h : T.proves (T.Reflect p)) :
    T.proves p :=
  T.mp h (T.mp (T.modal_loeb fp) (T.necessitate h))

theorem reflection_iff (fp : T.FixedPoint p) :
    T.proves (T.Reflect p) ↔ T.proves p :=
  ⟨T.loeb fp, T.weaken (T.box p)⟩

/-- With bottom as falsity, this instance says "there is no proof of
    falsity". Consistency itself is the *external* hypothesis. -/
theorem no_internal_consistency (fp : T.FixedPoint T.bottom) (ok : T.Consistent) :
    ¬ T.proves (T.Reflect T.bottom) :=
  fun h => ok (T.loeb fp h)

theorem no_global_reflection (fp : T.FixedPoint T.bottom) (ok : T.Consistent) :
    ¬ ∀ q, T.proves (T.Reflect q) :=
  fun all => T.no_internal_consistency fp ok (all T.bottom)

/-- This restriction applies to a proposed certificate only if the theory
    itself proves the indicated implication. -/
theorem no_internal_certificate (fp : T.FixedPoint T.bottom) (ok : T.Consistent)
    (certificate : F) (strong : T.proves (T.arr certificate (T.Reflect T.bottom))) :
    ¬ T.proves certificate :=
  fun h => T.no_internal_consistency fp ok (T.mp strong h)

end Theory

/- A separate truth argument. The liar equivalence and disquotation already
   conflict at one sentence. Nothing here constructs a code for that sentence. -/
theorem no_total_truth {F : Type u} (holds : F → Prop) (truth : F → F)
    (liar : ∃ q, holds q ↔ ¬ holds (truth q)) :
    ¬ ∀ q, holds (truth q) ↔ holds q := by
  obtain ⟨q, h⟩ := liar
  intro disquote
  have neg : ¬ holds q := fun hq => h.mp hq ((disquote q).mpr hq)
  exact neg (h.mpr (fun ht => neg ((disquote q).mp ht)))

/-!
## A consistent model with external reflection

A sentence is a predicate on stages. A theorem holds at every stage.
At stage n, □p means that p holds at all m < n. In particular □p always
holds at stage zero. This is a model of the abstract laws, with no claim
that its theorems are computably enumerable.
-/
namespace Stages

abbrev Sentence := Nat → Prop

def earlier (p : Sentence) (n : Nat) : Prop := ∀ m, m < n → p m

def theory : Theory Sentence where
  arr p q n := p n → q n
  bottom _ := False
  box := earlier
  proves p := ∀ n, p n
  k _ _ _ ha _ := ha
  s _ _ _ _ h f x := h x (f x)
  mp h a n := h n (a n)
  necessitate h _ m _ := h m
  distribute _ _ _ h a m hm := h m hm (a m hm)
  introspect _ _ h _ hm k hk := h k (Nat.lt_trans hk hm)

/-- A concrete fixed point. If every earlier stage supports its own
    induction step, strong induction supplies every earlier instance of p. -/
theorem fixed_point (p : Sentence) : theory.FixedPoint p := by
  let d : Sentence := fun n => earlier p n → p n
  refine ⟨d, ?_, ?_⟩
  · intro n dn previous
    apply dn
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      exact previous m hm (fun k hk => ih k hk (Nat.lt_trans hk hm))
  · intro n step previous
    exact step (fun m hm _ => previous m hm)

/-- This admissible rule concerns proofs at all stages. Internal reflection
    instead needs an implication at each stage separately. -/
theorem external_reflection (p : Sentence) (h : theory.proves (theory.box p)) :
    theory.proves p :=
  fun n => h (n + 1) n (Nat.lt_succ_self n)

theorem consistent : theory.Consistent := fun h => h 0

theorem separation :
    (∀ p, theory.proves (theory.box p) → theory.proves p) ∧
    ¬ theory.proves (theory.Reflect theory.bottom) :=
  ⟨external_reflection, theory.no_internal_consistency (fixed_point _) consistent⟩

end Stages

/-!
## An external check of a restricted object calculus

The finite proof tree records open hypotheses, the K and S schemes and modus
ponens. Lean can inspect the tree and interpret its formulas. The syntax
has no predicate talking about the soundness of this checker.
-/
namespace Calculus

inductive Formula (Atom : Type u) where
  | atom (x : Atom)
  | bottom
  | arr (a b : Formula Atom)

variable {Atom : Type u}

inductive Proof : Formula Atom → Type u where
  | hyp (a) : Proof a
  | k (a b) : Proof (.arr a (.arr b a))
  | s (a b c) : Proof (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))
  | mp {a b} (f : Proof (.arr a b)) (x : Proof a) : Proof b

variable {a b : Formula Atom}

/-- All open leaves, retaining order and repetitions. -/
def premises : {p : Formula Atom} → Proof p → List (Formula Atom)
  | _, .hyp q => [q]
  | _, .k _ _ => []
  | _, .s _ _ _ => []
  | _, .mp f x => premises f ++ premises x

/-- Independent specification by a path to a hypothesis leaf. -/
inductive Uses (q : Formula Atom) : {p : Formula Atom} → Proof p → Prop where
  | leaf : Uses q (.hyp q)
  | left {a b} {f : Proof (.arr a b)} {x : Proof a} : Uses q f → Uses q (.mp f x)
  | right {a b} {f : Proof (.arr a b)} {x : Proof a} : Uses q x → Uses q (.mp f x)

-- Direct elimination on membership avoids the propositional extensionality
-- dependency of the corresponding simplification lemmas in Lean 4.19.
private theorem only_member {α : Type u} {x y : α} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h => cases h

private theorem append_cases {α : Type u} {x : α} {xs ys : List α}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons a xs ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ hm =>
      cases ih hm with
      | inl hx => exact .inl (.tail _ hx)
      | inr hy => exact .inr hy

theorem exact_premises (d : Proof a) (q : Formula Atom) :
    q ∈ premises d ↔ Uses q d := by
  constructor
  · induction d with
    | hyp p =>
      intro h
      have eq : q = p := only_member h
      cases eq
      exact .leaf
    | k | s => intro h; cases h
    | mp f x ihf ihx =>
      intro h
      rcases append_cases h with hf | hx
      · exact .left (ihf hf)
      · exact .right (ihx hx)
  · intro h
    induction h with
    | leaf => exact .head _
    | left _ ih => exact List.mem_append_left _ ih
    | right _ ih => exact List.mem_append_right _ ih

def eval (v : Atom → Prop) : Formula Atom → Prop
  | .atom x => v x
  | .bottom => False
  | .arr p q => eval v p → eval v q

/-- A model of the extracted premises satisfies the conclusion. Lean's
    implication and induction on the proof tree justify the object rules. -/
theorem sound (d : Proof a) (v : Atom → Prop)
    (valid : ∀ q ∈ premises d, eval v q) : eval v a := by
  induction d with
  | hyp p => exact valid p List.mem_cons_self
  | k => exact fun x _ => x
  | s => exact fun h f x => h x (f x)
  | mp f x ihf ihx =>
    exact ihf (fun q hq => valid q (List.mem_append_left _ hq))
      (ihx (fun q hq => valid q (List.mem_append_right _ hq)))

theorem closed_valid (d : Proof a) (closed : premises d = []) (v : Atom → Prop) :
    eval v a := by
  apply sound d v
  intro q h
  rw [closed] at h
  cases h

theorem no_closed_bottom (Atom : Type u) :
    ¬ ∃ d : Proof (Formula.bottom (Atom := Atom)), premises d = [] := by
  rintro ⟨d, closed⟩
  exact closed_valid d closed (fun _ => False)

theorem closed_identity (p : Formula Atom) :
    ∃ d : Proof (.arr p p), premises d = [] :=
  ⟨.mp (.mp (.s p (.arr p p) p) (.k p (.arr p p))) (.k p p), rfl⟩

/-- Exact dependencies of one proof can exceed those of another proof
    of the same conclusion. In particular, a used premise may be dispensable. -/
theorem dispensable (different : b ≠ a) :
    ∃ d e : Proof a, Uses b d ∧ ¬ Uses b e ∧
      premises d = [a, b] ∧ premises e = [a] := by
  refine ⟨.mp (.mp (.k a b) (.hyp a)) (.hyp b), .hyp a, .right .leaf, ?_, rfl, rfl⟩
  exact fun h => different (only_member ((exact_premises _ _).mpr h))

end Calculus
end Reflection
