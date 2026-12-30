import Std

/-!
# What can a record tell an observer about correctness?

Two separate questions are formalised here. Can one select a name without
privileging a spelling? Can one verify a proposed answer when only some
standards are known directly? The second result allows arbitrary verifiers,
including ones that privilege a spelling. Both concern what the observer
can read. A record may be supplied externally.
-/
namespace ReasoningObserver

universe u v w

section Names
variable {E : Type u} {L : Type v} {I : Type w}

/-- A renaming that leaves a record unchanged must fix any equivariant
    output at that record. No group laws are needed for this direction. -/
theorem no_equivariant_choice {S : Type w} (rename : S → E → E)
    (relabel : S → L → L) (e : E)
    (moves : ∀ a, ∃ s, rename s e = e ∧ relabel s a ≠ a) :
    ¬ ∃ pick : E → L, ∀ s x, pick (rename s x) = relabel s (pick x) := by
  rintro ⟨pick, respects⟩
  obtain ⟨s, same, different⟩ := moves (pick e)
  exact different ((respects s e).symm.trans (congrArg pick same))

/-- The record here is an indexed family of labels. Indices stay fixed.
    A change of spelling is any map with a two-sided inverse. -/
def Equivariant (pick : (I → L) → L) : Prop :=
  ∀ f g : L → L, (∀ a, g (f a) = a) → (∀ a, f (g a) = a) →
    ∀ x y : I → L, (∀ i, y i = f (x i)) → pick y = f (pick x)

private def swap [DecidableEq L] (a b z : L) : L :=
  if z = a then b else if z = b then a else z

private theorem swap_left [DecidableEq L] (a b : L) : swap a b a = b :=
  if_pos rfl

private theorem swap_right [DecidableEq L] (a b : L) : swap a b b = a := by
  by_cases h : b = a
  · subst b
    exact swap_left _ _
  · exact (if_neg h).trans (if_pos rfl)

private theorem swap_other [DecidableEq L] {a b z : L} (ha : z ≠ a) (hb : z ≠ b) :
    swap a b z = z := (if_neg ha).trans (if_neg hb)

private theorem undo [DecidableEq L] (a b z : L) :
    swap a b (swap a b z) = z := by
  by_cases ha : z = a
  · rw [ha, swap_left, swap_right]
  · by_cases hb : z = b
    · rw [hb, swap_right, swap_left]
    · rw [swap_other ha hb, swap_other ha hb]

/-- If a selector names an unseen label, every other unseen label equals it.
    Otherwise transposing the two labels fixes the entire input. -/
theorem unseen_unique [DecidableEq L] {pick : (I → L) → L}
    (respects : Equivariant pick) (x : I → L)
    (absent : ∀ i, x i ≠ pick x) (b : L) (spare : ∀ i, x i ≠ b) :
    pick x = b := by
  have h := respects (swap (pick x) b) (swap (pick x) b)
    (undo _ _) (undo _ _) x x (fun i => (swap_other (absent i) (spare i)).symm)
  exact h.trans (swap_left _ _)

/-- For a proposed name a, one other unused name suffices. The positive
    selector just reads a coordinate. Membership must be decidable here. -/
theorem can_name_iff [DecidableEq L] (x : I → L) (a b : L)
    [Decidable (∃ i, x i = a)] (different : a ≠ b) (spare : ∀ i, x i ≠ b) :
    (∃ pick, Equivariant pick ∧ pick x = a) ↔ ∃ i, x i = a := by
  constructor
  · rintro ⟨pick, respects, h⟩
    by_cases found : ∃ i, x i = a
    · exact found
    · have absent : ∀ i, x i ≠ pick x := fun i eq => found ⟨i, eq.trans h⟩
      exact (different (h.symm.trans (unseen_unique respects x absent b spare))).elim
  · rintro ⟨i, hi⟩
    exact ⟨fun y => y i, fun _ _ _ _ _ _ h => h i, hi⟩

private theorem other_bit (a b : Bool) : (!a) = b ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- The spare-label condition matters. With two labels and one observation,
    returning the missing label respects every bijective renaming. -/
theorem boolean_exception :
    Equivariant (fun x : Unit → Bool => !x ()) ∧
    ∀ x : Unit → Bool, ∀ i, x i ≠ (!x ()) := by
  constructor
  · intro f g left _ x y same
    change (!y ()) = f (!x ())
    rw [same ()]
    apply (other_bit _ _).mpr
    intro eq
    have h := congrArg g eq
    rw [left, left] at h
    exact (other_bit _ _).mp rfl h
  · rintro x ⟨⟩ h
    exact (other_bit _ _).mp rfl h

end Names

section Standards
variable {X : Type u} {A : X → Prop} {E : X → X → Prop}

/-- A indicates directly trusted answers. E indicates pairs whose true
    answers can be compared. A difference bit is true for unequal answers.
    The observer can inspect every available comparison, in any order. -/
structure Record (A : X → Prop) (E : X → X → Prop) where
  known : ∀ x, A x → Bool
  differs : ∀ x y, E x y → Bool

def Fits (r : Record A E) (s : X → Bool) : Prop :=
  (∀ x h, r.known x h = s x) ∧
  (∀ x y h, r.differs x y h = (s x ^^ s y))

/-- Every standard generates a consistent record. -/
def observe (A : X → Prop) (E : X → X → Prop) (s : X → Bool) : Record A E :=
  ⟨fun x _ => s x, fun x y _ => s x ^^ s y⟩

theorem fits_observe (A : X → Prop) (E : X → X → Prop) (s : X → Bool) :
    Fits (observe A E s) s := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- A silent change spares the anchors and is constant across each edge. -/
def Silent (A : X → Prop) (E : X → X → Prop) (flip : X → Bool) : Prop :=
  (∀ x, A x → flip x = false) ∧ (∀ x y, E x y → flip x = flip y)

private theorem xor_zero (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem square (a b c d : Bool) :
    (a ^^ b) = (c ^^ d) ↔ (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Characterise all rival standards for the same record. -/
theorem fits_iff_silent {r : Record A E} {s : X → Bool} (hs : Fits r s)
    (t : X → Bool) : Fits r t ↔ Silent A E (fun x => s x ^^ t x) := by
  constructor
  · intro ht
    exact ⟨fun x h => (xor_zero _ _).mpr ((hs.1 x h).symm.trans (ht.1 x h)),
      fun x y h => (square _ _ _ _).mp ((hs.2 x y h).symm.trans (ht.2 x y h))⟩
  · intro m
    exact ⟨fun x h => (hs.1 x h).trans ((xor_zero _ _).mp (m.1 x h)),
      fun x y h => (hs.2 x y h).trans ((square _ _ _ _).mpr (m.2 x y h))⟩

/-- The entire proposed behaviour is fixed and available to the verifier.
    The verdict at q must be right for every compatible standard.
    Inconsistent records impose no obligation. -/
def Exact (A : X → Prop) (E : X → X → Prop) (report : X → Bool) (q : X)
    (accept : Record A E → Prop) : Prop :=
  ∀ r s, Fits r s → (accept r ↔ report q = s q)

/-- A semantic criterion. The positive predicate may quantify over all
    fitting standards, so it need not be a decision procedure. -/
theorem exact_iff_no_hidden_flip (A : X → Prop) (E : X → X → Prop)
    (report : X → Bool) (q : X) :
    (∃ accept, Exact A E report q accept) ↔
      ∀ flip, Silent A E flip → flip q = false := by
  constructor
  · rintro ⟨accept, exactness⟩ flip silent
    let r := observe A E report
    have fit : Fits r report := fits_observe A E report
    have yes := (exactness r report fit).mpr rfl
    let rival := fun x => report x ^^ flip x
    have other : Fits r rival := by
      apply (fits_iff_silent fit rival).mpr
      have cancel (x : X) : (report x ^^ rival x) = flip x := by
        unfold rival
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      exact ⟨fun x h => (cancel x).trans (silent.1 x h),
        fun x y h => (cancel x).trans ((silent.2 x y h).trans (cancel y).symm)⟩
    have eq := (exactness r rival other).mp yes
    have h := congrArg (fun b => report q ^^ b) eq
    change (report q ^^ report q) = (report q ^^ (report q ^^ flip q)) at h
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h
    exact h.symm
  · intro safe
    refine ⟨fun r => ∃ t, Fits r t ∧ report q = t q, ?_⟩
    intro r s hs
    constructor
    · rintro ⟨t, ht, eq⟩
      exact eq.trans ((xor_zero _ _).mp (safe _ ((fits_iff_silent ht s).mp hs)))
    · exact fun eq => ⟨s, hs, eq⟩

/-- Routes carry data so they can be used to compute a verdict. Either
    direction of a recorded comparison transmits the known answer. -/
inductive Route (A : X → Prop) (E : X → X → Prop) : X → Type u where
  | start (x : X) (h : A x) : Route A E x
  | forward {x y : X} (p : Route A E x) (h : E x y) : Route A E y
  | backward {x y : X} (p : Route A E y) (h : E x y) : Route A E x

def decode (r : Record A E) {q : X} : Route A E q → Bool
  | .start x h => r.known x h
  | .forward p h => decode r p ^^ r.differs _ _ h
  | .backward p h => r.differs _ _ h ^^ decode r p

theorem decode_correct {r : Record A E} {s : X → Bool} (fit : Fits r s)
    {q : X} (path : Route A E q) : decode r path = s q := by
  induction path with
  | start x h => exact fit.1 x h
  | forward p h ih =>
    rw [decode, ih, fit.2 _ _ h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  | backward p h ih =>
    rw [decode, ih, fit.2 _ _ h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

def verify (report : X → Bool) {q : X} (path : Route A E q) (r : Record A E) : Bool :=
  decide (report q = decode r path)

theorem verify_exact (report : X → Bool) {q : X} (path : Route A E q) :
    Exact A E report q (fun r => verify report path r = true) := by
  intro r s fit
  change decide (report q = decode r path) = true ↔ report q = s q
  rw [decode_correct fit path]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

def Grounded (A : X → Prop) (E : X → X → Prop) (q : X) := Nonempty (Route A E q)

/-- With decidable reachability, flip every component lacking an anchor. -/
theorem ungrounded_flip (A : X → Prop) (E : X → X → Prop)
    [DecidablePred (Grounded A E)] :
    Silent A E (fun x => if Grounded A E x then false else true) := by
  constructor
  · exact fun x h => if_pos (show Grounded A E x from ⟨.start x h⟩)
  · intro x y h
    by_cases reach : Grounded A E x
    · obtain ⟨p⟩ := reach
      exact (if_pos (show Grounded A E x from ⟨p⟩)).trans
        (if_pos (show Grounded A E y from ⟨.forward p h⟩)).symm
    · have missing : ¬ Grounded A E y := fun ⟨p⟩ => reach ⟨.backward p h⟩
      exact (if_neg reach).trans (if_neg missing).symm

/-- A finite path is an executable verification certificate. Necessity
    uses decidable reachability. The claim is pointwise in q, with no
    assumption that a uniform path search terminates on arbitrary graphs. -/
theorem verifier_iff_path (A : X → Prop) (E : X → X → Prop)
    [DecidablePred (Grounded A E)] (report : X → Bool) (q : X) :
    (∃ check : Record A E → Bool, Exact A E report q (fun r => check r = true)) ↔
      Grounded A E q := by
  constructor
  · rintro ⟨check, valid⟩
    have safe := (exact_iff_no_hidden_flip A E report q).mp ⟨_, valid⟩
    have h := safe _ (ungrounded_flip A E)
    by_cases reach : Grounded A E q
    · exact reach
    · rw [if_neg reach] at h
      contradiction
  · rintro ⟨p⟩
    exact ⟨verify report p, verify_exact report p⟩

/-- Even the complete table of true pairwise differences leaves a global
    reversal invisible. Supplying q ensures there is an answer at stake. -/
theorem all_comparisons_insufficient (report : X → Bool) (q : X) :
    ¬ ∃ accept, Exact (fun _ => False) (fun _ _ => True) report q accept := by
  intro existsCheck
  have safe := (exact_iff_no_hidden_flip _ _ report q).mp existsCheck
  have bad : true = false := safe (fun _ => true) ⟨fun _ h => h.elim, fun _ _ _ => rfl⟩
  contradiction

/-- On that very same comparison table one trusted answer suffices.
    The executable check uses only the anchor and one comparison. -/
theorem one_anchor_suffices (report : X → Bool) (q a : X) :
    ∃ check : Record (fun x => x = a) (fun _ _ => True) → Bool,
      Exact _ _ report q (fun r => check r = true) := by
  let path : Route (fun x => x = a) (fun _ _ => True) q :=
    .forward (.start a rfl) True.intro
  exact ⟨verify report path, verify_exact report path⟩

end Standards
end ReasoningObserver
