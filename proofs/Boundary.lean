import Std

/- A probe is an opaque handle. Following a link is the only way to acquire
   a new handle in this model. Links are fixed during a run. Nothing here
   assumes that the explorer can enumerate the type of all probes. -/
namespace Boundary
variable {P W V : Type}

inductive Reach (link : P → P → Prop) (root : P) : P → Prop where
  | start : Reach link root root
  | follow {p q} : Reach link root p → link p q → Reach link root q

structure Book (P : Type) where
  known : P → Prop
  visited : P → Prop

def initial (root : P) : Book P := ⟨fun p => p = root, fun _ => False⟩
def Pending (s : Book P) (p : P) : Prop := s.known p ∧ ¬s.visited p
def Closed (s : Book P) : Prop := ∀ p, s.known p → s.visited p

def expand (s : Book P) (p : P) (report : P → Prop) : Book P :=
  ⟨fun q => s.known q ∨ report q, fun q => s.visited q ∨ q = p⟩

-- Completeness of each report is a premise. It can be independently
-- reviewed for just the visited handles. No global catalogue is required.
inductive Run (link : P → P → Prop) (root : P) : Nat → Book P → Prop where
  | init : Run link root 0 (initial root)
  | step {n s p report} : Run link root n s → Pending s p →
      (∀ q, report q ↔ link p q) →
      Run link root (n+1) (expand s p report)

variable {link : P → P → Prop} {root : P} {n : Nat} {s : Book P}

structure Valid (link : P → P → Prop) (root : P) (s : Book P) : Prop where
  start : s.known root
  sound : ∀ p, s.known p → Reach link root p
  accounted : ∀ p, s.visited p → s.known p
  exposed : ∀ p q, s.visited p → link p q → s.known q

theorem invariant (run : Run link root n s) : Valid link root s := by
  induction run with
  | init =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro p h
      change p = root at h
      exact h.symm ▸ Reach.start
    · intro p h
      exact False.elim h
    · intro p q h
      exact False.elim h
  | @step n s p report _ pending faithful ih =>
    refine ⟨Or.inl ih.start, ?_, ?_, ?_⟩
    · intro q h
      rcases h with old | new
      · exact ih.sound q old
      · exact .follow (ih.sound p pending.1) ((faithful q).mp new)
    · intro q h
      rcases h with old | rfl
      · exact Or.inl (ih.accounted q old)
      · exact Or.inl pending.1
    · intro q r h edge
      rcases h with old | rfl
      · exact Or.inl (ih.exposed q r old edge)
      · exact Or.inr ((faithful r).mpr edge)

-- An empty frontier is equivalent to complete exploration of the
-- root's directed component. This statement also applies to infinite graphs.
theorem closure_iff (run : Run link root n s) :
    Closed s ↔ ∀ p, s.visited p ↔ Reach link root p := by
  have ok := invariant run
  constructor
  · intro closed p
    refine ⟨fun h => ok.sound p (ok.accounted p h), ?_⟩
    intro reach
    induction reach with
    | start => exact closed _ ok.start
    | follow _ edge ih => exact closed _ (ok.exposed _ _ ih edge)
  · intro exactness p known
    exact (exactness p).mpr (ok.sound p known)

-- A finite cover is needed by this bound, not by the exploration rule.
-- Each completed visit consumes a fresh element of the cover.
theorem visit_bound (run : Run link root n s) (cover : List P)
    (covers : ∀ p, Reach link root p → p ∈ cover) :
    ∃ remaining : List P, n + remaining.length = cover.length ∧
      ∀ p, Reach link root p → ¬ s.visited p → p ∈ remaining := by
  classical
  induction run with
  | init =>
    exact ⟨cover, Nat.zero_add _, fun p h _ => covers p h⟩
  | @step n s p report before pending _ ih =>
    obtain ⟨xs, size, contains⟩ := ih
    have mem := contains p ((invariant before).sound p pending.1) pending.2
    refine ⟨xs.erase p, ?_, ?_⟩
    · have pos : 0 < xs.length := List.length_pos_of_mem mem
      rw [List.length_erase_of_mem mem]
      omega
    · intro q reach fresh
      have ne : q ≠ p := fun e => fresh (Or.inr e)
      exact (List.mem_erase_of_ne ne).mpr (contains q reach (fun h => fresh (Or.inl h)))

-- Any order works. A stopped worker and a successfully closed frontier
-- are different conditions. No scheduling or response-time guarantee follows.
theorem finite_completion (run : Run link root n s) (cover : List P)
    (covers : ∀ p, Reach link root p → p ∈ cover) :
    n ≤ cover.length ∧ (n = cover.length → Closed s) := by
  obtain ⟨xs, size, _⟩ := visit_bound run cover covers
  constructor
  · omega
  · intro h p known
    apply Classical.byContradiction
    intro fresh
    have longer : Run link root (n+1) (expand s p (link p)) :=
      .step run ⟨known,fresh⟩ (fun _ => Iff.rfl)
    obtain ⟨ys, size', _⟩ := visit_bound longer cover covers
    omega

-- A measurement profile is the function of readings on the given handles.
-- The decoder may be noncomputable and is constrained only on realised profiles.
def profile (available : P → Prop) (read : W → P → V) (w : W) :
    {p // available p} → V := fun p => read w p.val

def Decodes (available : P → Prop) (read : W → P → V) (goal : W → Prop) : Prop :=
  ∃ d : ({p // available p} → V) → Prop,
    ∀ w, d (profile available read w) ↔ goal w

theorem decodes_iff (available : P → Prop) (read : W → P → V) (goal : W → Prop) :
    Decodes available read goal ↔
    ∀ x y, (∀ p, available p → read x p = read y p) → (goal x ↔ goal y) := by
  constructor
  · rintro ⟨d,correct⟩ x y same
    have eq : profile available read x = profile available read y :=
      funext (fun p => same p.val p.property)
    rw [← correct x, ← correct y, eq]
  · intro sufficient
    refine ⟨fun v => ∃ y, profile available read y = v ∧ goal y, ?_⟩
    intro w
    constructor
    · rintro ⟨y, h, good⟩
      exact (sufficient y w (fun p hp => congrFun h ⟨p,hp⟩)).mp good
    · intro good
      exact ⟨w,rfl,good⟩

-- This criterion quantifies over pairs of worlds, with no vocabulary of
-- primitive names. Every target-changing pair needs a reachable witness.
theorem decision_iff (run : Run link root n s) (closed : Closed s)
    (read : W → P → V) (goal : W → Prop) :
    Decodes s.visited read goal ↔
    ∀ x y, ¬ (goal x ↔ goal y) → ∃ p, Reach link root p ∧ read x p ≠ read y p := by
  have exactness := (closure_iff run).mp closed
  rw [decodes_iff]
  constructor
  · intro enough x y different
    apply Classical.byContradiction
    intro absent
    apply different
    apply enough x y
    intro p seen
    apply Classical.byContradiction
    intro apart
    exact absent ⟨p,(exactness p).mp seen,apart⟩
  · intro separates x y same
    apply Classical.byContradiction
    intro apart
    obtain ⟨p,reach,neq⟩ := separates x y apart
    exact neq (same p ((exactness p).mpr reach))

-- A policy can choose its next question from all reachable handles after
-- each answer. This is at least as permissive as gradual discovery. A tree
-- may branch infinitely, but every path must terminate. Fix any random seed
-- before representing a randomised policy by such a tree.
inductive Policy (available : P → Prop) (V : Type) (Answer : Type) where
  | stop : Answer → Policy available V Answer
  | ask (p : P) : available p → (V → Policy available V Answer) → Policy available V Answer

variable {available : P → Prop} {Answer : Type}

def evaluate (read : W → P → V) (x : W) : Policy available V Answer → Answer
  | .stop a => a
  | .ask p _ next => evaluate read x (next (read x p))

theorem adaptive_agreement (read : W → P → V) (x y : W)
    (same : ∀ p, available p → read x p = read y p) (policy : Policy available V Answer) :
    evaluate read x policy = evaluate read y policy := by
  induction policy with
  | stop => rfl
  | ask p hp next ih =>
    rw [evaluate, evaluate, same p hp]
    exact ih _

theorem adaptive_obstruction (read : W → P → V) (goal : W → Answer)
    (x y : W) (same : ∀ p, available p → read x p = read y p)
    (different : goal x ≠ goal y) :
    ¬ ∃ policy : Policy available V Answer, ∀ w, evaluate read w policy = goal w := by
  rintro ⟨policy, correct⟩
  exact different ((correct x).symm.trans
    ((adaptive_agreement read x y same policy).trans (correct y)))

-- If the domain of worlds is fixed, answering every Boolean question is
-- equivalent to separating its worlds. The explorer need not name the
-- individual questions. It does need a justification of the domain.
theorem universal_iff (run : Run link root n s) (closed : Closed s)
    (read : W → P → V) :
    (∀ goal : W → Prop, Decodes s.visited read goal) ↔
    ∀ x y, x ≠ y → ∃ p, Reach link root p ∧ read x p ≠ read y p := by
  constructor
  · intro all x y ne
    exact (decision_iff run closed read (fun w => x = w)).mp
      (all _) x y (fun same => ne (same.mp rfl))
  · intro separate goal
    apply (decision_iff run closed read goal).mpr
    intro x y different
    exact separate x y (fun eq => different (eq ▸ Iff.rfl))

-- There is an extension of every nonempty domain in which an additional
-- fact is invisible to every existing probe. No universal certification over
-- unrestricted extensions follows from complete coverage on the old domain.
theorem fresh_coordinate (read : W → P → V) (base : W) (allowed : P → Prop) :
    ¬ ∃ policy : Policy allowed V Bool,
      ∀ w : W × Bool, evaluate (fun u : W × Bool => read u.1) w policy = w.2 := by
  exact adaptive_obstruction (available := allowed)
    (fun u : W × Bool => read u.1) (fun u => u.2)
    (base, false) (base, true) (fun _ _ => rfl) (by decide : false ≠ true)

-- An empty local frontier can coexist with a hidden edge. The same
-- completed book has a valid run for the reported graph, while a
-- different graph has an additional reachable probe.
theorem omitted_link :
    ∃ b : Book Bool, Run (fun _ _ => False) false 1 b ∧ Closed b ∧
      Reach (fun p q => p = false ∧ q = true) false true ∧ ¬ b.visited true := by
  let b := expand (initial false) false (fun _ => False)
  refine ⟨b, .step .init ⟨rfl, id⟩ (fun _ => Iff.rfl), ?_,
    .follow .start ⟨rfl,rfl⟩, ?_⟩
  · intro p h
    exact Or.inr (h.elim id False.elim)
  · intro h
    exact h.elim id (by decide : true ≠ false)

end Boundary

/-!
A shift has one place. Either worker can take it for one fare. On revision
the unique authorised carer must stay home. The roster is fixed before
dispatch and remains valid throughout the shift. Each received message
truthfully identifies that carer. The log includes only messages received
by the inclusive cutoff. A delayed message and a lost one both look silent.

A delivery law describes the *possible* receipt times for each carer.
None means no receipt. Its bounds must come from outside the observed log.
-/
namespace Boundary.Care

inductive Worker where
  | a | b
  deriving DecidableEq

def Worker.other : Worker → Worker
  | .a => .b
  | .b => .a

abbrev Law := Worker → Option Nat → Prop

structure History (law : Law) where
  carer : Worker
  stamp : Option Nat
  possible : law carer stamp

inductive Probe where
  | wallet | message

inductive Reading where
  | funds (oneFare : Bool)
  | report (seen : Option Worker)

def arrived (cut : Nat) : Option Nat → Prop
  | none => False
  | some t => t ≤ cut

instance (cut : Nat) (stamp : Option Nat) : Decidable (arrived cut stamp) := by
  cases stamp <;> simp only [arrived] <;> infer_instance

variable {law : Law}

def read (fare : Bool) (cut : Nat) (h : History law) : Probe → Reading
  | .wallet => .funds fare
  | .message => .report (if arrived cut h.stamp then some h.carer else none)

def guaranteed (law : Law) (cut : Nat) (c : Worker) : Prop :=
  ∀ t, law c t → arrived cut t

def identifies (law : Law) (cut : Nat) (fare : Bool) : Prop :=
  Decodes (fun _ => True) (read (law := law) fare cut) (fun h => h.carer = .a)

-- Changing the goal from "is a shift affordable?" to "who can leave?"
-- can change the answer even when neither the wallet nor the job changes.
theorem work_only (law : Law) (cut : Nat) :
    Decodes (fun p => p = .wallet)
      (fun w : Bool × History law => read w.1 cut w.2)
      (fun w => w.1 = true) := by
  exact ⟨fun log => log ⟨.wallet, rfl⟩ = .funds true, fun _ => by
    simp [profile, read]⟩

theorem silent_pair (cut : Nat) (fare : Bool)
    (ha : ¬ guaranteed law cut .a) (hb : ¬ guaranteed law cut .b) :
    ∃ x y : History law, x.carer = .a ∧ y.carer = .b ∧
      ∀ p, read fare cut x p = read fare cut y p := by
  have missed (c : Worker) (absent : ¬ guaranteed law cut c) :
      ∃ t, law c t ∧ ¬ arrived cut t := by
    obtain ⟨t, bad⟩ := Classical.not_forall.mp absent
    exact ⟨t, Classical.byContradiction (fun h => bad (fun ht => False.elim (h ht))),
      fun shown => bad (fun _ => shown)⟩
  obtain ⟨s, hs, lateA⟩ := missed .a ha
  obtain ⟨t, ht, lateB⟩ := missed .b hb
  refine ⟨⟨.a,s,hs⟩, ⟨.b,t,ht⟩, rfl, rfl, ?_⟩
  intro p
  cases p <;> simp [read, lateA, lateB]

-- Silence is informative if one carer *cannot* produce a silent log.
theorem identifies_iff (cut : Nat) (fare : Bool) :
    identifies law cut fare ↔ guaranteed law cut .a ∨ guaranteed law cut .b := by
  rw [identifies, decodes_iff]
  constructor
  · intro enough
    apply Classical.byContradiction
    intro h
    obtain ⟨x, y, hx, hy, same⟩ :=
      silent_pair cut fare (mt Or.inl h) (mt Or.inr h)
    have bad := (enough x y (fun p _ => same p)).mp hx
    rw [hy] at bad
    contradiction
  · intro timely x y same
    have eq := same .message trivial
    by_cases sx : arrived cut x.stamp
    · by_cases sy : arrived cut y.stamp
      · simp [read, sx, sy] at eq
        rw [eq]
      · simp [read, sx, sy] at eq
    · by_cases sy : arrived cut y.stamp
      · simp [read, sx, sy] at eq
      · have excludes (c : Worker) (g : guaranteed law cut c) :
            x.carer ≠ c ∧ y.carer ≠ c :=
          ⟨fun e => sx (g _ (e ▸ x.possible)), fun e => sy (g _ (e ▸ y.possible))⟩
        rcases timely with a | b
        · have h := excludes .a a
          simp [h.1, h.2]
        · have h := excludes .b b
          cases ex : x.carer <;> cases ey : y.carer <;> simp_all

-- A policy can adaptively query either probe any number of times.
-- With exactly two workers the only safe dispatch is the other worker.
def canDispatch (law : Law) (cut : Nat) (fare : Bool) : Prop :=
  ∃ policy : Policy (fun _ : Probe => True) Reading Worker, ∀ h : History law,
    fare = true ∧ evaluate (read fare cut) h policy = h.carer.other

def send (silentCarer : Worker) : Policy (fun _ : Probe => True) Reading Worker :=
  .ask .message trivial fun answer =>
    match answer with
    | .report (some c) => .stop c.other
    | _ => .stop silentCarer.other

theorem dispatch_iff (cut : Nat) (fare : Bool) (actual : History law) :
    canDispatch law cut fare ↔ fare = true ∧ identifies law cut fare := by
  rw [identifies_iff]
  constructor
  · rintro ⟨policy, ok⟩
    refine ⟨(ok actual).1, ?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨x, y, hx, hy, same⟩ :=
      silent_pair cut fare (mt Or.inl bad) (mt Or.inr bad)
    exact adaptive_obstruction (available := fun _ => True)
      (read fare cut) (fun h => h.carer.other) x y (fun p _ => same p)
      (by simp [hx, hy, Worker.other]) ⟨policy, fun h => (ok h).2⟩
  · rintro ⟨paid, ha | hb⟩
    · refine ⟨send .b, fun h => ⟨paid, ?_⟩⟩
      rcases h with ⟨c, t, ht⟩
      cases c
      · simp [send, evaluate, read, ha t ht]
      · by_cases seen : arrived cut t <;> simp [send, evaluate, read, seen]
    · refine ⟨send .a, fun h => ⟨paid, ?_⟩⟩
      rcases h with ⟨c, t, ht⟩
      cases c
      · by_cases seen : arrived cut t <;> simp [send, evaluate, read, seen]
      · simp [send, evaluate, read, hb t ht]

def bounded (last : Worker → Nat) : Law :=
  fun c t => arrived (last c) t

theorem sharp_deadline (last : Worker → Nat) (cut : Nat) (fare : Bool) :
    identifies (bounded last) cut fare ↔ min (last .a) (last .b) ≤ cut := by
  have bound (c : Worker) : guaranteed (bounded last) cut c ↔ last c ≤ cut := by
    constructor
    · intro h
      exact h (some (last c)) (Nat.le_refl _)
    · intro h t ht
      cases t with
      | none => exact ht
      | some _ => exact Nat.le_trans ht h
  rw [identifies_iff, bound, bound]
  omega

theorem omission_defeats_identification (cut : Nat) (fare : Bool)
    (lost : ∀ c, law c none) : ¬ identifies law cut fare := by
  rw [identifies_iff]
  rintro (a | b)
  · exact a none (lost .a)
  · exact b none (lost .b)

end Boundary.Care
