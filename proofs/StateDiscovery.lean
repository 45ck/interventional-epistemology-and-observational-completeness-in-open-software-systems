import Std

/- Deterministic Moore machines. An action word is read left to right.
   The empty word tests the present output. The state bound is a hypothesis
   on the world, and a list covering the states may include duplicates.
   No order, arithmetic, or decidable equality is assumed on observations. -/
namespace StateDiscovery

variable {S T A O : Type} {N M k : Nat}

/-- A certificate of a cardinality upper bound, independent of the transition rule. -/
def AtMost (S : Type) (N : Nat) : Prop :=
  ∃ states : List S, states.length ≤ N ∧ ∀ s, s ∈ states

theorem fin_bound (n : Nat) : AtMost (Fin n) n := by
  refine ⟨List.finRange n, by simp, ?_⟩
  intro s
  have h : s.val < (List.finRange n).length := by simp
  apply List.mem_of_getElem (i := s.val) (h := h)
  rw [List.getElem_finRange]
  apply Fin.ext
  rfl

private theorem count_le (l cover : List S) (fresh : l.Nodup)
    (incl : ∀ s ∈ l, s ∈ cover) : l.length ≤ cover.length := by
  classical
  induction l generalizing cover with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp fresh
    have ha' := incl a (by simp)
    have sub : ∀ s ∈ l, s ∈ cover.erase a := by
      intro s hs
      have ne : s ≠ a := by
        intro eq
        exact ha (eq ▸ hs)
      exact (List.mem_erase_of_ne ne).mpr (incl s (by simp [hs]))
    have smaller := ih _ hl sub
    rw [List.length_erase_of_mem ha'] at smaller
    have := List.length_pos_of_mem ha'
    rw [List.length_cons]
    omega

theorem AtMost.count (limit : AtMost S N) (l : List S) (fresh : l.Nodup) :
    l.length ≤ N := by
  obtain ⟨cover, size, all⟩ := limit
  exact Nat.le_trans (count_le l cover fresh (fun s _ => all s)) size

variable (step : S → A → S) (out : S → O)

/-- A row consists of all outputs after suffixes of length at most k. -/
def Agree (k : Nat) (x y : S) : Prop :=
  ∀ w : List A, w.length ≤ k → out (w.foldl step x) = out (w.foldl step y)

variable {step out} {x y z : S}

theorem Agree.symm (h : Agree step out k x y) : Agree step out k y x :=
  fun w hw => (h w hw).symm

theorem Agree.trans (h : Agree step out k x y) (g : Agree step out k y z) :
    Agree step out k x z := fun w hw => (h w hw).trans (g w hw)

theorem Agree.weaken (h : Agree step out (k+1) x y) :
    Agree step out k x y := fun w hw => h w (by omega)

-- If two rows can still diverge, some pair splits at the very next depth.
-- Discard an initial action while the current pair still agrees one step deeper.
private theorem next_split (h : Agree step out k x y) (w : List A)
    (diff : out (w.foldl step x) ≠ out (w.foldl step y)) :
    ∃ p q, Agree step out k p q ∧ ¬ Agree step out (k+1) p q := by
  induction w generalizing x y with
  | nil => exact False.elim (diff (h [] (by simp)))
  | cons a w ih =>
    by_cases more : Agree step out (k+1) x y
    · apply ih (x := step x a) (y := step y a) _ diff
      intro v hv
      exact more (a :: v) (by simp [hv])
    · exact ⟨x, y, h, more⟩

private theorem unique_rep {l : List S}
    (sep : l.Pairwise (fun p q => ¬ Agree step out k p q))
    (hx : x ∈ l) (hy : y ∈ l) (same : Agree step out k x y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hx with rfl | hx1 <;> rcases List.mem_cons.mp hy with rfl | hy1
    · rfl
    · exact False.elim (head _ hy1 same)
    · exact False.elim (head _ hx1 same.symm)
    · exact ih tail hx1 hy1

-- Of two states splitting now, at least one lacks a representative at the
-- new depth. Otherwise their old representatives coincide, a contradiction.
private theorem fresh_rep {l : List S}
    (sep : l.Pairwise (fun p q => ¬ Agree step out k p q))
    (same : Agree step out k x y) (diff : ¬ Agree step out (k+1) x y) :
    ∃ s, ∀ t ∈ l, ¬ Agree step out (k+1) s t := by
  by_cases rep : ∃ t ∈ l, Agree step out (k+1) x t
  · obtain ⟨t, ht, xt⟩ := rep
    refine ⟨y, ?_⟩
    intro u hu yu
    have eq := unique_rep sep ht hu ((xt.weaken.symm.trans same).trans yu.weaken)
    subst u
    exact diff (xt.trans yu.symm)
  · exact ⟨x, fun t ht xt => rep ⟨t, ht, xt⟩⟩

private theorem many_rows (h : Agree step out k x y) (w : List A)
    (diff : out (w.foldl step x) ≠ out (w.foldl step y)) :
    ∃ l : List S, l.length = k+2 ∧ l.Pairwise (fun p q => ¬ Agree step out k p q) := by
  induction k with
  | zero =>
    refine ⟨[w.foldl step x, w.foldl step y], rfl, ?_⟩
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    exact fun same => diff (same [] (by simp))
  | succ k ih =>
    obtain ⟨l, size, sep⟩ := ih h.weaken
    obtain ⟨p, q, old, new⟩ := next_split h.weaken w diff
    obtain ⟨s, hs⟩ := fresh_rep sep old new
    refine ⟨s :: l, by rw [List.length_cons, size], List.pairwise_cons.mpr ⟨hs, ?_⟩⟩
    exact sep.imp (fun neq eq => neq eq.weaken)

/-- Even depth N−2 suffices. If two states still diverge, the next split
    would require one more representative in addition to the current rows. -/
theorem suffix_bound_improved (limit : AtMost S N) (h : Agree step out (N-2) x y) (w : List A) :
    out (w.foldl step x) = out (w.foldl step y) := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨l, size, sep⟩ := many_rows h w diff
  obtain ⟨p, q, old, new⟩ := next_split h w diff
  obtain ⟨s, hs⟩ := fresh_rep sep old new
  have fresh : (s :: l).Nodup := by
    refine List.nodup_cons.mpr ⟨fun mem => hs s mem (fun _ _ => rfl), ?_⟩
    apply sep.imp
    intro p q neq eq
    subst q
    exact neq (fun _ _ => rfl)
  have tooMany := limit.count _ fresh
  rw [List.length_cons] at tooMany
  omega

/-- Within one N-state machine, a depth N−1 row determines the entire future. -/
theorem suffix_bound (limit : AtMost S N) (h : Agree step out (N-1) x y) (w : List A) :
    out (w.foldl step x) = out (w.foldl step y) :=
  suffix_bound_improved limit (fun v hv => h v (by omega)) w

/-- State y can be visited from x in at most k actions. -/
def Visits (step : S → A → S) (x : S) (k : Nat) (y : S) : Prop :=
  ∃ w : List A, w.length ≤ k ∧ w.foldl step x = y

theorem Visits.start (step : S → A → S) (x : S) (k : Nat) :
    Visits step x k x := ⟨[], Nat.zero_le k, rfl⟩

theorem Visits.weaken (h : Visits step x k y) : Visits step x (k+1) y := by
  obtain ⟨v, short, endpt⟩ := h
  exact ⟨v, by omega, endpt⟩

theorem Visits.advance (h : Visits step x k y) (a : A) :
    Visits step x (k+1) (step y a) := by
  obtain ⟨v, short, endpt⟩ := h
  exact ⟨v ++ [a], by simp [short], by simp [List.foldl_append, endpt]⟩

-- A path leaving the k-step region has a first edge crossing its boundary.
private theorem crossing (w : List A) (inside : Visits step x k y)
    (outside : ¬ Visits step x k (w.foldl step y)) :
    ∃ z, Visits step x (k+1) z ∧ ¬ Visits step x k z := by
  induction w generalizing y with
  | nil => exact False.elim (outside inside)
  | cons a w ih =>
    by_cases hit : Visits step x k (step y a)
    · exact ih hit outside
    · exact ⟨step y a, inside.advance a, hit⟩

private theorem many_visits (w : List A) (outside : ¬ Visits step x k (w.foldl step x)) :
    ∃ l : List S, l.length = k+2 ∧ l.Nodup ∧ ∀ s ∈ l, Visits step x (k+1) s := by
  induction k with
  | zero =>
    obtain ⟨z, hz, new⟩ := crossing w (Visits.start step x 0) outside
    have ne : z ≠ x := fun eq => new (eq.symm ▸ Visits.start step x 0)
    refine ⟨[z, x], rfl, by simp [ne], ?_⟩
    intro s hs
    simp at hs
    rcases hs with rfl | rfl
    · exact hz
    · exact Visits.start step _ _
  | succ k ih =>
    have outside' : ¬ Visits step x k (w.foldl step x) := fun h => outside h.weaken
    obtain ⟨z, hz, new⟩ := crossing w (Visits.start step x (k+1)) outside
    obtain ⟨l, size, fresh, within⟩ := ih outside'
    refine ⟨z :: l, by rw [List.length_cons, size], ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun mem => new (within z mem), fresh⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | mem
      · exact hz
      · exact (within s mem).weaken

/-- Every reachable state has an access word of length at most N−1. -/
theorem access_bound (limit : AtMost S N) (step : S → A → S) (x : S) (w : List A) :
    Visits step x (N-1) (w.foldl step x) := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨l, size, fresh, _⟩ := many_visits w outside
  have := limit.count l fresh
  omega

theorem AtMost.sum (left : AtMost S N) (right : AtMost T M) :
    AtMost (Sum S T) (N+M) := by
  obtain ⟨xs, nx, hx⟩ := left
  obtain ⟨ys, ny, hy⟩ := right
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · intro s
    cases s with
    | inl x => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, hx x, rfl⟩))
    | inr y => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y, hy y, rfl⟩))

/-- For two different machines the bound uses the sum of their state budgets.
    Agreement is behavioral, without a claim that the hidden states are identical. -/
theorem identification_improved (left : AtMost S N) (right : AtMost T M)
    {step' : T → A → T} {out' : T → O} {t : T}
    (same : ∀ w : List A, w.length ≤ N+M-2 →
      out (w.foldl step x) = out' (w.foldl step' t)) (w : List A) :
    out (w.foldl step x) = out' (w.foldl step' t) := by
  let joint : Sum S T → A → Sum S T := fun s a =>
    Sum.elim (fun p => Sum.inl (step p a)) (fun q => Sum.inr (step' q a)) s
  let readout : Sum S T → O := Sum.elim out out'
  have runL (v : List A) (p : S) : v.foldl joint (.inl p) = .inl (v.foldl step p) := by
    induction v generalizing p with
    | nil => rfl
    | cons a v ih => exact ih (step p a)
  have runR (v : List A) (q : T) : v.foldl joint (.inr q) = .inr (v.foldl step' q) := by
    induction v generalizing q with
    | nil => rfl
    | cons a v ih => exact ih (step' q a)
  have h : Agree joint readout (N+M-2) (.inl x) (.inr t) := by
    intro v hv
    rw [runL, runR]
    exact same v hv
  have full := suffix_bound_improved (left.sum right) h w
  rw [runL, runR] at full
  exact full

theorem identification (left : AtMost S N) (right : AtMost T M)
    {step' : T → A → T} {out' : T → O} {t : T}
    (same : ∀ w : List A, w.length ≤ N+M-1 →
      out (w.foldl step x) = out' (w.foldl step' t)) (w : List A) :
    out (w.foldl step x) = out' (w.foldl step' t) := by
  exact identification_improved left right (fun v hv => same v (by omega)) w

/- Reconstruction from observations. "table" can take arbitrary values past
   depth N+d for a suffix depth d. A representative is just a short action word. The learner
   compares outputs without observing or naming any underlying state. -/
variable {d : Nat} {table : List A → O} {move : List A → A → List A}

def MatchesTable (table : List A → O) (N d : Nat) (move : List A → A → List A) : Prop :=
  ∀ u : List A, u.length ≤ N-1 → ∀ a,
    (move u a).length ≤ N-1 ∧
    ∀ v : List A, v.length ≤ d → table (move u a ++ v) = table (u ++ [a] ++ v)

/-- There is always a matching short row for each one-action extension. -/
theorem table_closed (limit : AtMost S N)
    (obs : ∀ w : List A, w.length ≤ N+d → table w = out (w.foldl step x)) :
    ∃ move, MatchesTable table N d move := by
  have pos : 1 ≤ N := limit.count [x] (by simp)
  let move := fun (u : List A) (a : A) => Classical.choose (access_bound limit step x (u ++ [a]))
  refine ⟨move, ?_⟩
  intro u hu a
  have reach : (move u a).length ≤ N-1 ∧
      (move u a).foldl step x = (u ++ [a]).foldl step x :=
    Classical.choose_spec (access_bound limit step x (u ++ [a]))
  obtain ⟨short, same⟩ := reach
  refine ⟨short, ?_⟩
  intro v hv
  rw [obs _ (by simp only [List.length_append]; omega),
      obs _ (by simp only [List.length_append, List.length_singleton]; omega),
      List.foldl_append, List.foldl_append (l := u ++ [a]), same]

/-- Any choice among matching rows predicts all future outputs. The proof
    does not assume access to correct table entries beyond length N+d. -/
theorem replay_correct (limit : AtMost S N) (depth : N-2 ≤ d)
    (obs : ∀ w : List A, w.length ≤ N+d → table w = out (w.foldl step x))
    (fit : MatchesTable table N d move) (w : List A) :
    table (w.foldl move []) = out (w.foldl step x) := by
  have pos : 1 ≤ N := limit.count [x] (by simp)
  have aux (u : List A) (short : u.length ≤ N-1) :
      table (w.foldl move u) = out (w.foldl step (u.foldl step x)) := by
    induction w generalizing u with
    | nil => exact obs u (by omega)
    | cons a w ih =>
      obtain ⟨small, matchRow⟩ := fit u short a
      have h : Agree step out (N-2) ((move u a).foldl step x) (step (u.foldl step x) a) := by
        intro v hv
        have evidence := matchRow v (by omega)
        rw [obs _ (by simp only [List.length_append]; omega),
            obs _ (by simp only [List.length_append, List.length_singleton]; omega)] at evidence
        simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using evidence
      exact (ih _ small).trans (suffix_bound_improved limit h w)
  exact aux [] (by simp)


/-- Use all access words through N−1, one action and suffixes through N−2.
    At N=1 this still queries the one-action extensions with an empty suffix. -/
theorem replay_correct_improved (limit : AtMost S N)
    (obs : ∀ w : List A, w.length ≤ N+(N-2) → table w = out (w.foldl step x))
    (fit : MatchesTable table N (N-2) move) (w : List A) :
    table (w.foldl move []) = out (w.foldl step x) :=
  replay_correct limit (Nat.le_refl _) obs fit w

/- Unary chains attain the separate suffix and access bounds. This does
   not assert a lower bound on the number of queries of every learner. -/
def countdown (x : Fin N) (_ : Unit) : Fin N := ⟨x.val - 1, by omega⟩

def atZero (x : Fin N) : Bool := decide (x.val = 0)

private theorem countdown_run (w : List Unit) (x : Fin N) :
    (w.foldl countdown x).val = x.val - w.length := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    simp only [countdown]
    omega

/-- For every N=k+3, some states first differ after N−2 actions. -/
theorem suffix_tight (k : Nat) :
    ∃ p q : Fin (k+3), Agree countdown atZero k p q ∧ ¬ Agree countdown atZero (k+1) p q := by
  refine ⟨⟨k+1, by omega⟩, ⟨k+2, by omega⟩, ?_, ?_⟩
  · intro w hw
    simp only [atZero, countdown_run]
    have h1 : k+1-w.length ≠ 0 := by omega
    have h2 : k+2-w.length ≠ 0 := by omega
    simp [h1, h2]
  · intro eq
    have check := eq (List.replicate (k+1) ()) (by simp)
    simp only [atZero, countdown_run, List.length_replicate] at check
    simp at check
    omega

/-- For every N=k+2, some reachable state needs N−1 actions. -/
theorem access_tight (k : Nat) :
    ∃ p q : Fin (k+2), Visits countdown p (k+1) q ∧ ¬ Visits countdown p k q := by
  refine ⟨⟨k+1, by omega⟩, ⟨0, by omega⟩, ?_, ?_⟩
  · refine ⟨List.replicate (k+1) (), by simp, ?_⟩
    apply Fin.ext
    simp [countdown_run]
  · rintro ⟨w, hw, heq⟩
    have h := congrArg Fin.val heq
    simp only [countdown_run] at h
    omega

end StateDiscovery
