import Std

/- A world consists of a response function and a standard. A bridge M
   specifies which pairs are allowed. It may encode a justification for
   linking the two, or merely a guess. The proofs do not certify that link.

   Identification here means exact recovery on allowed worlds. The general
   decoder is a relation, so no choice of a default for impossible records
   and no algorithm for deciding an arbitrary proposition are implicit. -/
namespace CriteriaIndependence

variable {Q A S E : Type}
abbrev Bridge (Q A S : Type) := (Q → A) → S → Prop
abbrev Evidence (Q A E : Type) := (Q → A) → E → Prop

def Possible (M : Bridge Q A S) (R : Evidence Q A E) (e : E) (s : S) :=
  ∃ f, M f s ∧ R f e

def Identifies (M : Bridge Q A S) (R : Evidence Q A E) :=
  ∃ read : E → S → Prop, ∀ f s, M f s → ∀ e, R f e → ∀ t, read e t ↔ t = s

/-- Independence still allows arbitrary restrictions on behaviour itself. -/
def Independent (M : Bridge Q A S) := ∀ f s, M f s → ∀ t, M f t

theorem every_standard_remains (M : Bridge Q A S) (free : Independent M)
    (R : Evidence Q A E) (e : E) (consistent : ∃ s, Possible M R e s) :
    ∀ t, Possible M R e t := by
  obtain ⟨s, f, allowed, recorded⟩ := consistent
  exact fun t => ⟨f, free f s allowed t, recorded⟩

theorem identifies_iff (M : Bridge Q A S) (R : Evidence Q A E) :
    Identifies M R ↔
      ∀ f g s t, M f s → M g t → ∀ e, R f e → R g e → s = t := by
  constructor
  · rintro ⟨read, correct⟩ f g s t hf hg e ef eg
    exact (correct g t hg e eg s).mp ((correct f s hf e ef s).mpr rfl)
  · intro unique
    refine ⟨Possible M R, ?_⟩
    intro f s hf e ef t
    constructor
    · rintro ⟨g, hg, eg⟩
      exact unique g f t s hg hf e eg ef
    · intro eq
      exact ⟨f, eq.symm ▸ hf, ef⟩

theorem independent_obstruction (M : Bridge Q A S) (free : Independent M)
    (R : Evidence Q A E) (e : E) (consistent : ∃ s, Possible M R e s)
    (x y : S) (apart : x ≠ y) : ¬ Identifies M R := by
  intro id
  obtain ⟨f, hf, ef⟩ := every_standard_remains M free R e consistent x
  exact apart ((identifies_iff M R).mp id f f x y hf (free f x hf y) e ef ef)

def full : Evidence Q A (Q → A) := fun f g => ∀ q, f q = g q

theorem full_iff (M : Bridge Q A S) :
    Identifies M full ↔ ∀ f g s t, M f s → M g t → (∀ q, f q = g q) → s = t := by
  constructor
  · intro id f g s t hf hg same
    exact (identifies_iff M full).mp id f g s t hf hg g same (fun _ => rfl)
  · intro unique
    exact (identifies_iff M full).mpr fun f g s t hf hg _ ef eg =>
      unique f g s t hf hg (fun q => (ef q).trans (eg q).symm)

/- A deterministic adaptive test can stop after any answer. A tree may
   branch infinitely but every run terminates. A record keeps the actual
   questions and returns, including repetitions and their order. -/
set_option genInjectivity false in
inductive Test (Q A : Type) where
  | stop
  | ask : Q → (A → Test Q A) → Test Q A

abbrev Log (Q A : Type) := List (Q × A)

def path : Test Q A → (Q → A) → List Q
  | .stop, _ => []
  | .ask q next, f => q :: path (next (f q)) f

def log : Test Q A → (Q → A) → Log Q A
  | .stop, _ => []
  | .ask q next, f => (q, f q) :: log (next (f q)) f

def record (p : Test Q A) : Evidence Q A (Log Q A) := fun f e => log p f = e

def Agree (qs : List Q) (f g : Q → A) := ∀ q, q ∈ qs → f q = g q

/-- Agreement need only hold along the actual path of the first world. -/
theorem log_iff_path (p : Test Q A) (f g : Q → A) :
    log p f = log p g ↔ Agree (path p f) f g := by
  induction p with
  | stop =>
    exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | ask q next ih =>
    constructor
    · intro eq
      have parts := List.cons.inj eq
      have same : f q = g q := congrArg Prod.snd parts.1
      have tails : log (next (f q)) f = log (next (g q)) g := parts.2
      rw [← same] at tails
      intro x hx
      cases hx with
      | head => exact same
      | tail _ hx => exact (ih _).mp tails x hx
    · intro agree
      have same : f q = g q := agree q (.head _)
      have tails := (ih (f q)).mpr fun x hx => agree x (.tail _ hx)
      change (q, f q) :: log (next (f q)) f = (q, g q) :: log (next (g q)) g
      rw [← same, tails]

theorem adaptive_agreement (p : Test Q A) (f g : Q → A) (same : ∀ q, f q = g q) :
    log p f = log p g :=
  (log_iff_path p f g).mpr fun q _ => same q

theorem adaptive_iff (M : Bridge Q A S) (p : Test Q A) :
    Identifies M (record p) ↔
      ∀ f g s t, M f s → M g t → Agree (path p f) f g → s = t := by
  constructor
  · intro id f g s t hf hg agree
    exact (identifies_iff M (record p)).mp id f g s t hf hg (log p g)
      ((log_iff_path p f g).mpr agree) rfl
  · intro unique
    apply (identifies_iff M (record p)).mpr
    intro f g s t hf hg e ef eg
    exact unique f g s t hf hg ((log_iff_path p f g).mp (Eq.trans ef (Eq.symm eg)))

def panel : List Q → Test Q A
  | [] => .stop
  | q :: qs => .ask q fun _ => panel qs

theorem panel_path (qs : List Q) (f : Q → A) : path (panel qs) f = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (List.cons q) ih

def Separates (M : Bridge Q A S) (qs : List Q) :=
  ∀ f g s t, M f s → M g t → Agree qs f g → s = t

theorem panel_iff (M : Bridge Q A S) (qs : List Q) :
    Identifies M (record (panel qs)) ↔ Separates M qs := by
  apply (adaptive_iff M (panel qs)).trans
  constructor
  · intro unique f g s t hf hg h
    apply unique f g s t hf hg
    rw [panel_path]
    exact h
  · intro sep f g s t hf hg h
    rw [panel_path] at h
    exact sep f g s t hf hg h

theorem cover_iff_full (M : Bridge Q A S) (qs : List Q) (cover : ∀ q, q ∈ qs) :
    Identifies M (record (panel qs)) ↔ Identifies M full := by
  apply (panel_iff M qs).trans
  apply Iff.trans _ (full_iff M).symm
  exact ⟨fun sep f g s t hf hg eq => sep f g s t hf hg (fun q _ => eq q),
    fun unique f g s t hf hg h => unique f g s t hf hg (fun q => h q (cover q))⟩

/- Two bridges accept every response function. Each separately makes
   the standard recoverable by one query. The choice between them is
   invisible even to a reader of the entire response function. -/
def align (q : Q) : Bridge Q Bool Bool := fun f s => s = f q
def oppose (q : Q) : Bridge Q Bool Bool := fun f s => s = !(f q)

theorem opposite_bridges (q : Q) :
    (∀ f, align q f (f q) ∧ oppose q f (!(f q))) ∧
    Identifies (align q) (record (panel [q])) ∧
    Identifies (oppose q) (record (panel [q])) ∧
    ¬ Identifies (fun f s => align q f s ∨ oppose q f s) full := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, (panel_iff _ _).mpr ?_, (panel_iff _ _).mpr ?_, ?_⟩
  · intro f g s t hf hg agree
    exact Eq.trans hf ((agree q (.head _)).trans (Eq.symm hg))
  · intro f g s t hf hg agree
    exact Eq.trans hf ((congrArg Bool.not (agree q (.head _))).trans (Eq.symm hg))
  · intro id
    let f : Q → Bool := fun _ => false
    exact Bool.false_ne_true ((full_iff _).mp id f f false true
      (.inl rfl) (.inr rfl) (fun _ => rfl))

/- With a finite answer alphabet an adaptive test has only finitely many
   branches. Collect a panel covering every possible path. This says
   nothing about the comparative sizes or costs of those procedures. -/
theorem left_mem {x : Q} {xs : List Q} (ys : List Q) (h : x ∈ xs) :
    x ∈ xs ++ ys := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem right_mem {x : Q} (xs : List Q) {ys : List Q} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .tail _ ih

theorem collect_panels (next : A → Test Q A)
    (ih : ∀ a, ∃ qs : List Q, ∀ (f : Q → A) q, q ∈ path (next a) f → q ∈ qs)
    (answers : List A) :
    ∃ qs : List Q, ∀ a, a ∈ answers → ∀ (f : Q → A) q, q ∈ path (next a) f → q ∈ qs := by
  induction answers with
  | nil => exact ⟨[], fun _ h => nomatch h⟩
  | cons a _ tail =>
    obtain ⟨xs, hx⟩ := ih a
    obtain ⟨ys, hy⟩ := tail
    refine ⟨xs ++ ys, ?_⟩
    intro b hb f q h
    cases hb with
    | head => exact left_mem ys (hx f q h)
    | tail _ hb => exact right_mem xs (hy b hb f q h)

theorem path_cover (answers : List A) (all : ∀ a, a ∈ answers) (p : Test Q A) :
    ∃ qs : List Q, ∀ (f : Q → A) q, q ∈ path p f → q ∈ qs := by
  induction p with
  | stop => exact ⟨[], fun _ _ h => h⟩
  | ask x next ih =>
    obtain ⟨qs, cover⟩ := collect_panels next ih answers
    refine ⟨x :: qs, ?_⟩
    intro f q h
    cases h with
    | head => exact .head _
    | tail _ h => exact .tail _ (cover (f x) (all _) f q h)

theorem adaptive_iff_finite_panel (M : Bridge Q A S)
    (answers : List A) (all : ∀ a, a ∈ answers) :
    (∃ p, Identifies M (record p)) ↔ ∃ qs, Separates M qs := by
  constructor
  · rintro ⟨p, id⟩
    obtain ⟨qs, cover⟩ := path_cover answers all p
    exact ⟨qs, fun f g s t hf hg agree => (adaptive_iff M p).mp id f g s t hf hg
      (fun q h => agree q (cover f q h))⟩
  · rintro ⟨qs, sep⟩
    exact ⟨panel qs, (panel_iff M qs).mpr sep⟩

/- A finite catalogue gives an executable decoder for any identifying test.
   It searches only for a match on the recorded answers. No comparison
   of standards, nor equality test on functions, is needed. -/
abbrev Catalogue (Q A S : Type) := List ((Q → A) × S)

def lookup [DecidableEq Q] [DecidableEq A] (p : Test Q A) (e : Log Q A) :
    Catalogue Q A S → Option S
  | [] => none
  | (f, s) :: xs => if log p f = e then some s else lookup p e xs

theorem lookup_sound [DecidableEq Q] [DecidableEq A] (p : Test Q A) (e : Log Q A)
    (xs : Catalogue Q A S) (t : S) (hit : lookup p e xs = some t) :
    ∃ f, (f, t) ∈ xs ∧ log p f = e := by
  induction xs with
  | nil => cases hit
  | cons w xs ih =>
    obtain ⟨f, s⟩ := w
    rw [lookup] at hit
    split at hit
    · next eq =>
      cases hit
      exact ⟨f, .head _, eq⟩
    · obtain ⟨g, h, eq⟩ := ih hit
      exact ⟨g, .tail _ h, eq⟩

theorem lookup_hit [DecidableEq Q] [DecidableEq A] (p : Test Q A) (f : Q → A)
    (s : S) (xs : Catalogue Q A S) (h : (f, s) ∈ xs) :
    ∃ t, lookup p (log p f) xs = some t := by
  induction h with
  | head => exact ⟨s, if_pos rfl⟩
  | tail w _ ih =>
    obtain ⟨g, t⟩ := w
    by_cases eq : log p g = log p f
    · exact ⟨t, if_pos eq⟩
    · obtain ⟨u, hit⟩ := ih
      exact ⟨u, (if_neg eq).trans hit⟩

theorem lookup_exact_iff [DecidableEq Q] [DecidableEq A] (M : Bridge Q A S)
    (xs : Catalogue Q A S) (catalogue : ∀ f s, M f s ↔ (f, s) ∈ xs) (p : Test Q A) :
    (∀ f s, M f s → lookup p (log p f) xs = some s) ↔ Identifies M (record p) := by
  constructor
  · intro correct
    refine ⟨fun e t => lookup p e xs = some t, ?_⟩
    intro f s hf e recorded t
    change log p f = e at recorded
    cases recorded
    exact ⟨fun hit => Option.some.inj (hit.symm.trans (correct f s hf)),
      fun eq => eq.symm ▸ correct f s hf⟩
  · intro id f s hf
    obtain ⟨t, hit⟩ := lookup_hit p f s xs ((catalogue f s).mp hf)
    obtain ⟨g, hg, eq⟩ := lookup_sound p _ xs t hit
    have same := (identifies_iff M (record p)).mp id g f t s
      ((catalogue g t).mpr hg) hf (log p f) eq rfl
    exact hit.trans (congrArg some same)

/- Full identifiability can hold even when no terminating test works.
   The bridge assigns true exactly when some natural-numbered answer is
   true. An isolated true outside the path on constant false changes the
   standard while preserving the entire transcript. -/
def anyYes : Bridge Nat Bool Bool :=
  fun f b => b = true ↔ ∃ n, f n = true

theorem anyYes_full : Identifies anyYes full := by
  apply (full_iff anyYes).mpr
  intro f g s t hf hg same
  have forward : s = true → t = true := by
    intro h
    obtain ⟨n, hn⟩ := hf.mp h
    exact hg.mpr ⟨n, (same n).symm.trans hn⟩
  have back : t = true → s = true := by
    intro h
    obtain ⟨n, hn⟩ := hg.mp h
    exact hf.mpr ⟨n, (same n).trans hn⟩
  cases s <;> cases t
  · rfl
  · exact back rfl
  · exact (forward rfl).symm
  · rfl

theorem fresh (qs : List Nat) : ∃ n, ∀ q, q ∈ qs → q < n := by
  induction qs with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons x _ ih =>
    obtain ⟨n, bound⟩ := ih
    refine ⟨x + n + 1, ?_⟩
    intro q h
    cases h with
    | head => exact Nat.lt_succ_of_le (Nat.le_add_right x n)
    | tail _ h => exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (bound q h))
        (Nat.le_add_left n x))

theorem anyYes_no_test : ¬ ∃ p, Identifies anyYes (record p) := by
  rintro ⟨p, id⟩
  let f : Nat → Bool := fun _ => false
  obtain ⟨n, beyond⟩ := fresh (path p f)
  let g : Nat → Bool := fun q => decide (q = n)
  have hf : anyYes f false := by
    constructor
    · intro h
      cases h
    · rintro ⟨q, h⟩
      exact h
  have hg : anyYes g true :=
    ⟨fun _ => ⟨n, decide_eq_true rfl⟩, fun _ => rfl⟩
  have agree : Agree (path p f) f g :=
    fun q h => (decide_eq_false (Nat.ne_of_lt (beyond q h))).symm
  exact Bool.false_ne_true ((adaptive_iff anyYes p).mp id f g false true hf hg agree)

/- The finite answer hypothesis in adaptive_iff_finite_panel matters.
   On natural-number answers, first ask 0 for an address, then read the
   value at its successor. No fixed finite panel recovers every value. -/
def indexed : Bridge Nat Nat Nat := fun f s => s = f (f 0 + 1)
def followIndex : Test Nat Nat := .ask 0 fun n => .ask (n + 1) fun _ => .stop

theorem indexed_adaptive : Identifies indexed (record followIndex) := by
  apply (adaptive_iff indexed followIndex).mpr
  intro f g s t hf hg agree
  have head : f 0 = g 0 := agree 0 (.head _)
  have value : f (f 0 + 1) = g (f 0 + 1) := agree _ (.tail _ (.head _))
  exact Eq.trans hf (value.trans ((congrArg (fun n => g (n + 1)) head).trans (Eq.symm hg)))

theorem indexed_no_panel : ¬ ∃ qs, Separates indexed qs := by
  rintro ⟨qs, sep⟩
  obtain ⟨n, beyond⟩ := fresh qs
  let f : Nat → Nat := fun _ => n
  let g : Nat → Nat := fun q => if q = n + 1 then n + 1 else n
  have hg : indexed g (n + 1) := by
    have zero : g 0 = n := if_neg (fun eq : 0 = n + 1 => nomatch eq)
    change n + 1 = g (g 0 + 1)
    rw [zero]
    exact (if_pos rfl).symm
  have agree : Agree qs f g := fun q h =>
    (if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt (beyond q h)))).symm
  exact Nat.ne_of_lt (Nat.lt_succ_self n) (sep f g n (n + 1) rfl hg agree)

end CriteriaIndependence
