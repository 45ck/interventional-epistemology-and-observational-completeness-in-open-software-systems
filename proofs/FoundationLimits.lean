import Std

/-!
# What a finite conversation with a consequence oracle can establish

The language consists of countably many named sentences. A finite presentation
may contain facts ⊢ 2i+1 and unary rules 2i ⊢ 2i+1. Both index lists are
finite, with no known upper bound. The learner may query *any* finite set
of premises and any conclusion. It can use the entire history at each step.

This is a counterexample family inside the finitary Tarskian consequence
relations. We do not assume substitution invariance under renaming sentences.
-/
namespace FoundationLimits

structure Basis where
  facts : List Nat
  rules : List Nat

abbrev Context := Nat → Prop

def Holds (B : Basis) (Γ : Context) (x : Nat) : Prop :=
  Γ x ∨ (x % 2 = 1 ∧ (x / 2 ∈ B.facts ∨ (x / 2 ∈ B.rules ∧ Γ (2 * (x / 2)))))

def finiteCtx (xs : List Nat) : Context := fun x => x ∈ xs

structure FinitaryTarski (C : Context → Context) : Prop where
  refl : ∀ Γ x, Γ x → C Γ x
  mono : ∀ Γ Δ, (∀ x, Γ x → Δ x) → ∀ y, C Γ y → C Δ y
  cut : ∀ Γ Δ, (∀ x, Δ x → C Γ x) → ∀ y, C Δ y → C Γ y
  finite : ∀ Γ y, C Γ y → ∃ xs : List Nat, (∀ x ∈ xs, Γ x) ∧ C (finiteCtx xs) y

-- All inferred sentences are odd. A rule therefore has to use a premise
-- supplied by the context, even when arbitrarily many cuts are allowed.
theorem even_iff (B : Basis) (Γ : Context) (i : Nat) :
    Holds B Γ (2*i) ↔ Γ (2*i) := by
  unfold Holds
  have h : 2*i % 2 ≠ 1 := by omega
  simp [h]

theorem finitary_tarski (B : Basis) : FinitaryTarski (Holds B) where
  refl _ _ hx := .inl hx
  mono _ _ sub _ hy := by
    rcases hy with hy | ⟨odd, hf | ⟨hr, hp⟩⟩
    · exact .inl (sub _ hy)
    · exact .inr ⟨odd, .inl hf⟩
    · exact .inr ⟨odd, .inr ⟨hr, sub _ hp⟩⟩
  cut _ _ sub _ hy := by
    rcases hy with hy | ⟨odd, hf | ⟨hr, hp⟩⟩
    · exact sub _ hy
    · exact .inr ⟨odd, .inl hf⟩
    · exact .inr ⟨odd, .inr ⟨hr, (even_iff _ _ _).mp (sub _ hp)⟩⟩
  finite _ y hy := by
    rcases hy with hy | ⟨odd, hf | ⟨hr, hp⟩⟩
    · exact ⟨[y], by simpa using hy, .inl (by simp [finiteCtx])⟩
    · exact ⟨[], by simp, .inr ⟨odd, .inl hf⟩⟩
    · exact ⟨[2 * (y / 2)], by simpa using hp, .inr ⟨odd, .inr ⟨hr, by simp [finiteCtx]⟩⟩⟩

structure Query where
  premises : List Nat
  conclusion : Nat

instance (B : Basis) (xs : List Nat) (x : Nat) :
    Decidable (Holds B (finiteCtx xs) x) := by
  unfold Holds finiteCtx
  infer_instance

def reply (B : Basis) (q : Query) : Bool :=
  decide (Holds B (finiteCtx q.premises) q.conclusion)

theorem reply_true (B : Basis) (xs : List Nat) (x : Nat) :
    reply B ⟨xs, x⟩ = true ↔ Holds B (finiteCtx xs) x := by
  exact decide_eq_true_iff

theorem fact_probe (B : Basis) (i : Nat) :
    reply B ⟨[], 2*i+1⟩ = true ↔ i ∈ B.facts := by
  have div : (2*i+1) / 2 = i := by omega
  have odd : (2*i+1) % 2 = 1 := by omega
  simp [reply_true, Holds, finiteCtx, div, odd]

theorem rule_probe (B : Basis) (i : Nat) :
    reply B ⟨[2*i], 2*i+1⟩ = true ↔ i ∈ B.facts ∨ i ∈ B.rules := by
  have div : (2*i+1) / 2 = i := by omega
  have odd : (2*i+1) % 2 = 1 := by omega
  simp [reply_true, Holds, finiteCtx, div, odd]

abbrev Transcript := List (Query × Bool)

inductive Step (α : Type) where
  | stop (result : α)
  | ask (q : Query)

abbrev Policy (α : Type) := Transcript → Step α

section Adaptive

variable {α : Type}

-- The history argument is newest first. The final argument lists the
-- remaining exchanges in chronological order. A proof of Stops witnesses
-- termination on this run only. Other paths may have unbounded length or loop.
inductive Stops (p : Policy α) (B : Basis) : Transcript → α → Transcript → Prop where
  | halt {h a} (done : p h = .stop a) : Stops p B h a []
  | ask {h q a t} (step : p h = .ask q)
      (tail : Stops p B ((q, reply B q) :: h) a t) :
      Stops p B h a ((q, reply B q) :: t)

variable {p : Policy α} {B D : Basis} {h t : Transcript} {a : α}

theorem replay (run : Stops p B h a t)
    (same : ∀ e ∈ t, reply B e.1 = reply D e.1) : Stops p D h a t := by
  induction run with
  | halt done => exact .halt done
  | @ask hist q ans log step _ ih =>
    have head : reply B q = reply D q := same _ (List.mem_cons_self)
    have tail := ih (fun e he => same e (List.mem_cons_of_mem _ he))
    rw [head] at tail ⊢
    exact .ask step tail

def above : List Nat → Nat
  | [] => 0
  | x :: xs => max (x+1) (above xs)

theorem smaller {i : Nat} {xs : List Nat} (hi : i ∈ xs) : i < above xs := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [above]
    rcases List.mem_cons.mp hi with rfl | hm
    · omega
    · have := ih hm
      omega

def addFact (B : Basis) (i : Nat) : Basis := ⟨i :: B.facts, B.rules⟩
def addRule (B : Basis) (i : Nat) : Basis := ⟨B.facts, i :: B.rules⟩

-- These equivalences describe all changed answers, including contexts
-- containing the conclusion already and contexts with infinitely many premises.
theorem fact_effect (B : Basis) (i : Nat) (Γ : Context) (x : Nat) :
    Holds (addFact B i) Γ x ↔ Holds B Γ x ∨ x = 2*i+1 := by
  simp only [Holds, addFact, List.mem_cons]
  have split : x = 2*i+1 ↔ x % 2 = 1 ∧ x / 2 = i := by omega
  rw [split]
  simp only [or_and_right, and_or_left, or_assoc, or_comm, or_left_comm]

theorem rule_effect (B : Basis) (i : Nat) (Γ : Context) (x : Nat) :
    Holds (addRule B i) Γ x ↔ Holds B Γ x ∨ (x = 2*i+1 ∧ Γ (2*i)) := by
  simp only [Holds, addRule, List.mem_cons]
  by_cases h : x / 2 = i
  · have split : x = 2*i+1 ↔ x % 2 = 1 := by omega
    rw [split, h]
    simp only [true_and, or_and_right, and_or_left, or_assoc, or_comm, or_left_comm]
  · have h' : x ≠ 2*i+1 := by omega
    simp [h, h']

theorem unchanged_theorems (B : Basis) (i x : Nat) :
    reply (addRule B i) ⟨[], x⟩ = reply B ⟨[], x⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp [reply_true, rule_effect, finiteCtx]

def inventory (B : Basis) (t : Transcript) : List Nat :=
  B.facts ++ B.rules ++ t.flatMap (fun e => e.1.conclusion :: e.1.premises)

-- Both new sentences are fresh, even among all the premises in the log.
theorem adaptive_rivals (run : Stops p B h a t) :
    ∃ i, (∀ n ∈ inventory B t, n < i) ∧
      Stops p (addFact B i) h a t ∧
      Stops p (addRule B i) h a t ∧
      reply B ⟨[], 2*i+1⟩ = false ∧
      reply (addFact B i) ⟨[], 2*i+1⟩ = true ∧
      (∀ x, reply (addRule B i) ⟨[], x⟩ = reply B ⟨[], x⟩) ∧
      reply B ⟨[2*i], 2*i+1⟩ = false ∧
      reply (addRule B i) ⟨[2*i], 2*i+1⟩ = true := by
  let i := above (inventory B t)
  have fresh : ∀ n ∈ inventory B t, n < i := fun _ hn => smaller hn
  have hf : i ∉ B.facts := by
    intro hmem
    exact Nat.lt_irrefl i (fresh i (by simp [inventory, hmem]))
  have hr : i ∉ B.rules := by
    intro hmem
    exact Nat.lt_irrefl i (fresh i (by simp [inventory, hmem]))
  have neq : ∀ e ∈ t, e.1.conclusion ≠ 2*i+1 := by
    intro e he
    have m : e.1.conclusion ∈ inventory B t := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self⟩
    have := fresh _ m
    omega
  refine ⟨i, fresh, replay run ?_, replay run ?_, ?_, ?_, unchanged_theorems _ _, ?_, ?_⟩
  · rintro ⟨⟨xs, x⟩, b⟩ he
    have ne : x ≠ 2*i+1 := neq _ he
    apply Bool.eq_iff_iff.mpr
    simp [reply_true, fact_effect, ne]
  · rintro ⟨⟨xs, x⟩, b⟩ he
    have ne : x ≠ 2*i+1 := neq _ he
    apply Bool.eq_iff_iff.mpr
    simp [reply_true, rule_effect, ne]
  · exact Bool.eq_false_iff.mpr (fun hy => hf ((fact_probe _ _).mp hy))
  · exact (fact_probe _ _).mpr List.mem_cons_self
  · exact Bool.eq_false_iff.mpr (fun hy => ((rule_probe _ _).mp hy).elim hf hr)
  · exact (rule_probe _ _).mpr (.inr List.mem_cons_self)

-- The learner may have a fixed candidate B built into it. Soundness only
-- requires that an acceptance mean B misses no true empty-premise consequence.
theorem no_fact_certificate {policy : Policy Bool} (run : Stops policy B [] true t)
    (sound : ∀ D log, Stops policy D [] true log →
      ∀ x, reply D ⟨[], x⟩ = true → reply B ⟨[], x⟩ = true) : False := by
  obtain ⟨i, _, alt, _, no, yes, _⟩ := adaptive_rivals run
  have bad := sound _ _ alt _ yes
  simp [no] at bad

-- Even if supplied with the exact theorem set of B, a sound learner cannot
-- certify that B covers all consequences of all finite sets of premises.
theorem no_rule_certificate {policy : Policy Bool} (run : Stops policy B [] true t)
    (sound : ∀ D, (∀ x, reply D ⟨[], x⟩ = reply B ⟨[], x⟩) →
      ∀ log, Stops policy D [] true log →
      ∀ q, reply D q = true → reply B q = true) : False := by
  obtain ⟨i, _, _, alt, _, _, same, no, yes⟩ := adaptive_rivals run
  have bad := sound _ same _ alt _ yes
  simp [no] at bad

end Adaptive

-- Positive control. At stage n, ask two questions at each index below n.
-- A rule with an axiomatic conclusion contributes nothing and is omitted.
def estimate (oracle : Query → Bool) (n : Nat) : Basis :=
  ⟨(List.range n).filter (fun i => oracle ⟨[], 2*i+1⟩),
   (List.range n).filter (fun i => !oracle ⟨[], 2*i+1⟩ && oracle ⟨[2*i], 2*i+1⟩)⟩

theorem estimate_facts (B : Basis) (n i : Nat) :
    i ∈ (estimate (reply B) n).facts ↔ i < n ∧ i ∈ B.facts := by
  simp [estimate, fact_probe]

theorem estimate_rules (B : Basis) (n i : Nat) :
    i ∈ (estimate (reply B) n).rules ↔ i < n ∧ i ∉ B.facts ∧ i ∈ B.rules := by
  simp [estimate, rule_probe, Bool.eq_false_iff, fact_probe]
  by_cases h : i ∈ B.facts <;> simp [h]

def Bounded (B : Basis) (n : Nat) : Prop := ∀ i ∈ B.facts ++ B.rules, i < n

-- With an externally justified index bound, the same finite test is decisive.
theorem exact_with_bound (B : Basis) (n : Nat) (bound : Bounded B n) (Γ : Context) (x : Nat) :
    Holds (estimate (reply B) n) Γ x ↔ Holds B Γ x := by
  simp only [Holds, estimate_facts, estimate_rules]
  by_cases hf : x / 2 ∈ B.facts
  · have lt := bound _ (List.mem_append_left _ hf)
    simp [hf, lt]
  · by_cases hr : x / 2 ∈ B.rules
    · have lt := bound _ (List.mem_append_right _ hr)
      simp [hf, hr, lt]
    · simp [hf, hr]

-- Without a supplied bound the estimator is still eventually correct on
-- ALL contexts at once. The witness N depends on the hidden presentation.
theorem identification_in_limit (B : Basis) :
    ∃ N, ∀ n ≥ N, ∀ Γ x, Holds (estimate (reply B) n) Γ x ↔ Holds B Γ x := by
  refine ⟨above (B.facts ++ B.rules), fun n hn => exact_with_bound B n ?_⟩
  intro i hi
  exact Nat.lt_of_lt_of_le (smaller hi) hn

-- Even the complete consequence relation cannot expose a redundant primitive.
theorem distinct_presentations :
    ∃ B D : Basis, 0 ∉ B.rules ∧ 0 ∈ D.rules ∧ (∀ Γ x, Holds B Γ x ↔ Holds D Γ x) := by
  refine ⟨⟨[0], []⟩, ⟨[0], [0]⟩, by decide, by decide, ?_⟩
  intro Γ x
  by_cases h : x / 2 = 0 <;> simp [Holds, h]

/-!
## Distinct minimum presentations with the very same consequences

In this separate three-atom example competitors may use arbitrary finite
premise lists (even empty ones) with one conclusion per rule. A consequence
belongs to every closed superset of the supplied premises.
-/
namespace Cycles

inductive Atom where
  | a | b | c
  deriving DecidableEq

open Atom
abbrev Presentation := List (List Atom × Atom)

def Closed (R : Presentation) (Δ : Atom → Prop) : Prop :=
  ∀ xs y, (xs, y) ∈ R → (∀ x ∈ xs, Δ x) → Δ y

def Entails (R : Presentation) (Γ : Atom → Prop) (y : Atom) : Prop :=
  ∀ Δ, (∀ x, Γ x → Δ x) → Closed R Δ → Δ y

def Presents (R : Presentation) : Prop :=
  ∀ Γ y, Entails R Γ y ↔ ∃ x, Γ x

def cycle (x y z : Atom) : Presentation := [([x], y), ([y], z), ([z], x)]
def forward := cycle a b c
def reverse := cycle a c b

theorem cycle_presents (x y z : Atom) (cover : ∀ t, t = x ∨ t = y ∨ t = z) :
    Presents (cycle x y z) := by
  intro Γ t
  constructor
  · intro ent
    -- A constant predicate is closed under every rule of this cycle.
    apply ent (fun _ => ∃ w, Γ w) (fun w hw => ⟨w, hw⟩)
    intro xs u edge given
    simp only [cycle, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
    rcases edge with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact given _ List.mem_cons_self
  · rintro ⟨w, hw⟩ Δ sub closed
    have xy : Δ x → Δ y := fun h => closed [x] y (by simp [cycle]) (by simpa using h)
    have yz : Δ y → Δ z := fun h => closed [y] z (by simp [cycle]) (by simpa using h)
    have zx : Δ z → Δ x := fun h => closed [z] x (by simp [cycle]) (by simpa using h)
    have hx : Δ x := by
      rcases cover w with rfl | rfl | rfl
      · exact sub _ hw
      · exact zx (yz (sub _ hw))
      · exact zx (sub _ hw)
    rcases cover t with rfl | rfl | rfl
    · exact hx
    · exact xy hx
    · exact yz (xy hx)

private theorem three_le (xs : List Atom) (all : ∀ x, x ∈ xs) : 3 ≤ xs.length := by
  match xs with
  | [] => exact False.elim (by simpa using all a)
  | [x] =>
    have h := And.intro (all a) (all b)
    cases x <;> simp at h
  | [x, y] =>
    have h := And.intro (all a) (And.intro (all b) (all c))
    cases x <;> cases y <;> simp at h
  | _ :: _ :: _ :: _ => simp

-- If y is absent from the conclusion column, the two other atoms form
-- a nonempty closed set excluding y. Thus every atom must be a conclusion.
theorem lower_bound (R : Presentation) (hR : Presents R) : 3 ≤ R.length := by
  have all : ∀ y, y ∈ R.map Prod.snd := by
    intro y
    apply Decidable.byContradiction
    intro missing
    have nonempty : ∃ x : Atom, x ≠ y := by
      cases y
      · exact ⟨b, by decide⟩
      · exact ⟨a, by decide⟩
      · exact ⟨a, by decide⟩
    have closed : Closed R (fun x => x ≠ y) := by
      intro xs z edge _ eq
      exact missing (List.mem_map.mpr ⟨(xs, z), edge, eq⟩)
    exact (hR (fun x => x ≠ y) y).mpr nonempty (fun x => x ≠ y) (fun _ hx => hx) closed rfl
  simpa using three_le _ all

theorem disjoint_minima :
    Presents forward ∧ Presents reverse ∧
    (∀ rule ∈ forward, rule ∉ reverse) ∧
    forward.length = 3 ∧ reverse.length = 3 ∧
    (∀ R, Presents R → 3 ≤ R.length) := by
  refine ⟨cycle_presents a b c ?_, cycle_presents a c b ?_, ?_, rfl, rfl, lower_bound⟩
  · intro t
    cases t <;> simp
  · intro t
    cases t <;> simp
  · intro rule hm
    simp [forward, cycle] at hm
    rcases hm with rfl | rfl | rfl <;> decide

end Cycles
end FoundationLimits
