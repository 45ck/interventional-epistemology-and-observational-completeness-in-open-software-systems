import Std

/- A trial starts at a fixed reset and returns a single reading after a
   finite word. The alphabet and readings may be opaque. The first results
   concern the entire response function. The last results address what a
   finite transcript can determine about that function. -/
namespace ActionAlgebra

variable {A B Q : Type}

/-- Two histories agree on every possible continuation, including stopping. -/
def FutureEq (f : List A → B) (u v : List A) : Prop :=
  ∀ t, f (u ++ t) = f (v ++ t)

/-- Two experiments agree after any preparation and before any further test. -/
def ContextEq (f : List A → B) (u v : List A) : Prop :=
  ∀ p t, f (p ++ u ++ t) = f (p ++ v ++ t)

def residual (f : List A → B) (u : List A) : List A → B :=
  fun t => f (u ++ t)

/-- Only futures reached by some history belong to the state space. -/
def State (f : List A → B) :=
  { r : List A → B // ∃ u, residual f u = r }

def state (f : List A → B) (u : List A) : State f :=
  ⟨residual f u, u, rfl⟩

theorem state_eq_iff (f : List A → B) (u v : List A) :
    state f u = state f v ↔ FutureEq f u v := by
  constructor
  · intro h t
    exact congrArg (fun s : State f => s.val t) h
  · intro h
    exact Subtype.ext (funext h)

theorem state_reachable (f : List A → B) (s : State f) :
    ∃ u, state f u = s := by
  obtain ⟨u, hu⟩ := s.property
  exact ⟨u, Subtype.ext hu⟩

/-- Updating a predictive state only precomposes its tests with the word. -/
def act (f : List A → B) (w : List A) (s : State f) : State f :=
  ⟨fun t => s.val (w ++ t), by
    obtain ⟨u, hu⟩ := s.property
    refine ⟨u ++ w, ?_⟩
    funext t
    rw [← hu]
    simp only [residual, List.append_assoc]⟩

theorem act_state (f : List A → B) (w u : List A) :
    act f w (state f u) = state f (u ++ w) := by
  apply Subtype.ext
  funext t
  simp only [act, state, residual, List.append_assoc]

theorem act_nil (f : List A → B) : act f [] = id := by
  funext s
  exact Subtype.ext rfl

theorem act_append (f : List A → B) (u v : List A) :
    act f (u ++ v) = act f v ∘ act f u := by
  funext s
  apply Subtype.ext
  funext t
  simp only [act, Function.comp_apply, List.append_assoc]

theorem recovers_reading (f : List A → B) (w : List A) :
    (act f w (state f [])).val [] = f w := by
  rw [act_state]
  simp only [state, residual, List.nil_append, List.append_nil]

/-- Every exact predictor refines the residual partition. Only the
    predictor's reachable outputs are needed, even if Q has junk states. -/
def Reachable (encode : List A → Q) :=
  { q : Q // ∃ u, encode u = q }

def reached (encode : List A → Q) (u : List A) : Reachable encode :=
  ⟨encode u, u, rfl⟩

def Factors (f : List A → B) (encode : List A → Q)
    (project : Reachable encode → State f) : Prop :=
  ∀ u, project (reached encode u) = state f u

theorem minimal_predictor (f : List A → B) (encode : List A → Q)
    (predict : Q → List A → B)
    (exactness : ∀ u t, predict (encode u) t = f (u ++ t)) :
    ∃ project : Reachable encode → State f,
      Factors f encode project ∧
      (∀ s, ∃ q, project q = s) ∧
      (∀ other, Factors f encode other → other = project) := by
  let project : Reachable encode → State f := fun q =>
    ⟨predict q.val, by
      obtain ⟨u, hu⟩ := q.property
      refine ⟨u, ?_⟩
      rw [← hu]
      exact (funext (exactness u)).symm⟩
  have factors : Factors f encode project := fun u =>
    Subtype.ext (funext (exactness u))
  refine ⟨project, factors, ?_, ?_⟩
  · intro s
    obtain ⟨u, hu⟩ := state_reachable f s
    exact ⟨reached encode u, (factors u).trans hu⟩
  · intro other h
    funext q
    obtain ⟨u, hu⟩ := q.property
    have eq : reached encode u = q := Subtype.ext hu
    rw [← eq, h u, factors u]

/-- In particular, folding any exact deterministic machine suffices. -/
theorem machine_minimal (f : List A → B) (start : Q)
    (step : Q → A → Q) (read : Q → B)
    (correct : ∀ u : List A, read (u.foldl step start) = f u) :
    ∃ project : Reachable (fun u => u.foldl step start) → State f,
      Factors f (fun u => u.foldl step start) project ∧
      (∀ s, ∃ q, project q = s) ∧
      (∀ other, Factors f (fun u => u.foldl step start) other → other = project) := by
  apply minimal_predictor f _ (fun q t => read (t.foldl step q))
  intro u t
  rw [← correct, List.foldl_append]

/-- Equality from reset can miss an effect after a different preparation.
    Equality of transformations accounts for all preparations and tests. -/
theorem act_eq_iff (f : List A → B) (u v : List A) :
    act f u = act f v ↔ ContextEq f u v := by
  constructor
  · intro h p
    have e := congrFun h (state f p)
    rw [act_state, act_state] at e
    exact (state_eq_iff f _ _).mp e
  · intro h
    funext s
    obtain ⟨p, hp⟩ := state_reachable f s
    rw [← hp, act_state, act_state]
    exact (state_eq_iff f _ _).mpr (h p)

/-- A concrete failure of the one-sided test. From reset neither word can
    start with false,true. Prepending false exposes the difference. -/
theorem preparation_matters :
    ∃ (f : List Bool → Bool) (u v : List Bool),
      state f u = state f v ∧ act f u ≠ act f v := by
  let f : List Bool → Bool := fun w => w.take 2 == [false, true]
  refine ⟨f, [true], [false, false], (state_eq_iff _ _ _).mpr ?_, ?_⟩
  · intro t
    cases t <;> rfl
  · intro h
    have impossible := (act_eq_iff _ _ _).mp h [false] []
    exact Bool.false_ne_true impossible.symm

/-- A finite list can be checked by right extensions alone. All entries
    also need a witness, since closure alone permits extra entries. -/
def Certificate (f : List A → B) (table : List (State f → State f)) : Prop :=
  id ∈ table ∧
  (∀ T ∈ table, ∀ a : A, act f [a] ∘ T ∈ table) ∧
  (∀ T ∈ table, ∃ w, act f w = T)

theorem certificate_iff_exact (f : List A → B)
    (table : List (State f → State f)) :
    Certificate f table ↔ (∀ T, T ∈ table ↔ ∃ w, act f w = T) := by
  constructor
  · rintro ⟨unit, closed, witnessed⟩
    have extend (v u : List A) (h : act f u ∈ table) : act f (u ++ v) ∈ table := by
      induction v generalizing u with
      | nil => simpa only [List.append_nil] using h
      | cons a v ih =>
        have ha : act f (u ++ [a]) ∈ table := by
          rw [act_append]
          exact closed _ h a
        simpa only [List.append_assoc, List.singleton_append] using ih _ ha
    intro T
    refine ⟨witnessed T, ?_⟩
    rintro ⟨w, rfl⟩
    exact extend w [] (by rw [act_nil]; exact unit)
  · intro exactTable
    refine ⟨(exactTable _).mpr ⟨[], act_nil f⟩, ?_, fun T => (exactTable T).mp⟩
    intro T h a
    obtain ⟨w, rfl⟩ := (exactTable T).mp h
    exact (exactTable _).mpr ⟨w ++ [a], act_append f w [a]⟩

/-- An operation outside a certified table cannot be expressed by any
    finite sequence of the supplied letters on the predictive states. -/
theorem missing_iff_unexpressible (f : List A → B)
    (table : List (State f → State f)) (cert : Certificate f table)
    (T : State f → State f) :
    T ∉ table ↔ ∀ w, act f w ≠ T := by
  constructor
  · intro h w hw
    exact h (((certificate_iff_exact f table).mp cert T).mpr ⟨w, hw⟩)
  · intro h ht
    obtain ⟨w, hw⟩ := ((certificate_iff_exact f table).mp cert T).mp ht
    exact h w hw

/-- Longest trial in a finite transcript. Empty transcripts have depth zero. -/
def depth : List (List A) → Nat
  | [] => 0
  | w :: ws => max w.length (depth ws)

theorem within_depth (ws : List (List A)) (w : List A) (hw : w ∈ ws) :
    w.length ≤ depth ws := by
  induction ws with
  | nil => simp at hw
  | cons v vs ih =>
    rw [depth]
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The two extensions keep every answer through depth d. The second
    changes the constant tail at exactly one later length. -/
def flat (f : List A → B) (d : Nat) (b : B) (w : List A) : B :=
  if w.length ≤ d then f w else b

def pulse (f : List A → B) (d k : Nat) (b c : B) (w : List A) : B :=
  if w.length = d + 1 + k then c else flat f d b w

def power (a : A) (d i : Nat) : List A := List.replicate (d + 1 + i) a

theorem flat_collapse (f : List A → B) (d : Nat) (b : B)
    (u v : List A) (hu : d < u.length) (hv : d < v.length) :
    act (flat f d b) u = act (flat f d b) v := by
  apply (act_eq_iff _ _ _).mpr
  intro p t
  simp only [flat, List.length_append]
  split <;> split <;> first | rfl | omega

theorem pulse_separates (f : List A → B) (d k : Nat) (a : A)
    (b c : B) (diff : b ≠ c) (i j : Fin k) (ne : i ≠ j) :
    state (pulse f d k b c) (power a d i.val) ≠
    state (pulse f d k b c) (power a d j.val) := by
  intro e
  have h := (state_eq_iff _ _ _).mp e (List.replicate (k - i.val) a)
  simp only [power, pulse, flat, List.length_append, List.length_replicate] at h
  have hi : d + 1 + i.val + (k - i.val) = d + 1 + k := by omega
  have hj : d + 1 + j.val + (k - i.val) ≠ d + 1 + k := by omega
  have beyond : ¬ d + 1 + j.val + (k - i.val) ≤ d := by omega
  rw [if_pos hi, if_neg hj, if_neg beyond] at h
  exact diff h.symm

/-- For any finite transcript consistent with f and any k, there are two
    completions. Every tested word gets its original answer. In one all
    words longer than the transcript collapse as operations. In the other
    k powers of one letter have identical immediate answers but pairwise
    different futures and transformations. Take k ≥ 2 for a disagreement. -/
theorem finite_transcript_rivals (f : List A → B) (ws : List (List A))
    (a : A) (b c : B) (diff : b ≠ c) (k : Nat) :
    ∃ g h : List A → B,
      (∀ w ∈ ws, g w = f w ∧ h w = f w) ∧
      (∀ u v, depth ws < u.length → depth ws < v.length → act g u = act g v) ∧
      (∀ i : Fin k, h (power a (depth ws) i.val) = b) ∧
      (∀ i j : Fin k, i ≠ j →
        state h (power a (depth ws) i.val) ≠ state h (power a (depth ws) j.val) ∧
        act h (power a (depth ws) i.val) ≠ act h (power a (depth ws) j.val)) := by
  let d := depth ws
  refine ⟨flat f d b, pulse f d k b c, ?_, flat_collapse f d b, ?_, ?_⟩
  · intro w hw
    have le : w.length ≤ d := within_depth ws w hw
    have ne : w.length ≠ d + 1 + k := by omega
    simp only [pulse, flat, if_neg ne, if_pos le, and_self]
  · intro i
    change pulse f d k b c (power a d i.val) = b
    have ne : d + 1 + i.val ≠ d + 1 + k := by omega
    have gt : ¬ d + 1 + i.val ≤ d := by omega
    simp only [power, pulse, flat, List.length_replicate, if_neg ne, if_neg gt]
  · intro i j ne
    have separated := pulse_separates f d k a b c diff i j ne
    refine ⟨separated, ?_⟩
    intro same
    have eq := congrFun same (state (pulse f d k b c) [])
    rw [act_state, act_state, List.nil_append, List.nil_append] at eq
    exact separated eq

/- An alphabet cannot certify its own exhaustiveness. Add a fresh letter
   (none), choosing its effect T on the same reachable predictive states.
   Every old trial is embedded by mapping each letter to some. -/
def extendedStep (f : List A → B) (T : State f → State f)
    (s : State f) : Option A → State f
  | some a => act f [a] s
  | none => T s

def extended (f : List A → B) (T : State f → State f)
    (w : List (Option A)) : B :=
  (w.foldl (extendedStep f T) (state f [])).val []

theorem old_word (f : List A → B) (T : State f → State f)
    (s : State f) (w : List A) :
    (w.map some).foldl (extendedStep f T) s = act f w s := by
  induction w generalizing s with
  | nil => rw [act_nil]; rfl
  | cons a w ih =>
    rw [List.map_cons, List.foldl_cons, ih, show a :: w = [a] ++ w from rfl, act_append]
    rfl

theorem old_readings (f : List A → B) (T : State f → State f) (w : List A) :
    extended f T (w.map some) = f w := by
  rw [extended, old_word, recovers_reading]

theorem one_new_letter (f : List A → B) (T : State f → State f)
    (p t : List A) :
    extended f T (p.map some ++ [none] ++ t.map some) = (T (state f p)).val t := by
  rw [extended, List.foldl_append, List.foldl_append, old_word, old_word,
      act_state, List.nil_append]
  change (T (state f p)).val (t ++ []) = _
  rw [List.append_nil]

/-- Any proposed effect for the extra letter preserves the entire old
    response function. Distinct effects can always be separated by one use
    of that letter between two old words. -/
theorem fresh_letter (f : List A → B) (T U : State f → State f)
    (distinct : T ≠ U) :
    (∀ w, extended f T (w.map some) = f w ∧ extended f U (w.map some) = f w) ∧
    (∃ p t : List A, extended f T (p.map some ++ [none] ++ t.map some) ≠
                     extended f U (p.map some ++ [none] ++ t.map some)) := by
  refine ⟨fun w => ⟨old_readings _ _ _, old_readings _ _ _⟩, ?_⟩
  apply Classical.byContradiction
  intro no
  apply distinct
  funext s
  obtain ⟨p, hp⟩ := state_reachable f s
  rw [← hp]
  apply Subtype.ext
  funext t
  apply Classical.byContradiction
  intro diff
  apply no
  exact ⟨p, t, by rw [one_new_letter, one_new_letter]; exact diff⟩

/-- If a candidate transformation is absent, there are two extensions
    indistinguishable on every old word. In one the new letter does nothing.
    In the other no old word can implement its effect. -/
theorem omitted_primitive (f : List A → B) (table : List (State f → State f))
    (cert : Certificate f table) (T : State f → State f) (absent : T ∉ table) :
    (∀ w, act f w ≠ T) ∧
    (∀ w, extended f id (w.map some) = f w ∧ extended f T (w.map some) = f w) ∧
    (∃ p t : List A, extended f id (p.map some ++ [none] ++ t.map some) ≠
                     extended f T (p.map some ++ [none] ++ t.map some)) := by
  have noWord := (missing_iff_unexpressible f table cert T).mp absent
  exact ⟨noWord, fresh_letter f id T (fun e => noWord [] ((act_nil f).trans e))⟩

end ActionAlgebra
