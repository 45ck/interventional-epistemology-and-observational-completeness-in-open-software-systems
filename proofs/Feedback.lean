import Std

/- A finite deterministic controller can execute a word, read one bit,
   branch, and continue. All reads are passive. The controller has memory.
   The terminal requirement refers to the last plant state only. -/
namespace Feedback
variable {A S : Type} (step : A → S → S) (read : S → Bool)

def run : List A → S → S
  | [], x => x
  | a :: w, x => run w (step a x)

theorem concat (p q : List A) (x : S) :
    run step (p ++ q) x = run step q (run step p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => exact ih (step a x)

def Involutions := ∀ a x, step a (step a x) = x

theorem rewind (rev : Involutions step) (p : List A) (x : S) :
    run step p.reverse (run step p x) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    rw [List.reverse_cons, concat]
    change step a (run step p.reverse (run step p (step a x))) = x
    rw [ih]
    exact rev a x

inductive Policy (A : Type) where
  | stop (w : List A)
  | ask (w : List A) (branch : Bool → Policy A)

def eval : Policy A → S → S
  | .stop w, x => run step w x
  | .ask w branch, x =>
    let y := run step w x
    eval (branch (read y)) y

def Same (x y : S) := ∀ p, read (run step p x) = read (run step p y)

theorem stable {x y : S} (eq : Same step read x y) (p : List A) :
    Same step read (run step p x) (run step p y) := by
  intro q
  simpa only [concat] using eq (p ++ q)

-- Necessity even for algorithms that do not undo their queries.
-- Every controller follows one common word on a whole blind class.
theorem collapse (t : Policy A) (x : S) :
    ∃ p, ∀ y, Same step read x y → eval step read t y = run step p y := by
  induction t generalizing x with
  | stop p => exact ⟨p,fun _ _ => rfl⟩
  | ask p branch ih =>
    obtain ⟨q,h⟩ := ih (read (run step p x)) (run step p x)
    refine ⟨p ++ q, ?_⟩
    intro y eq
    simp only [eval,concat,← eq p]
    exact h _ (stable step read eq p)

-- Build a tree from a finite menu of questions. The predicate D
-- includes only currently possible states. Empty branches are harmless.
theorem compile (rev : Involutions step) (goal : S → S)
    (menu : List (List A)) (D : S → Prop)
    (sufficient : ∀ x, D x → ∃ p, ∀ y, D y →
        (∀ q ∈ menu, read (run step q x) = read (run step q y)) →
        run step p y = goal y) :
    ∃ t, ∀ x, D x → eval step read t x = goal x := by
  induction menu generalizing D with
  | nil =>
    by_cases active : ∃ x, D x
    · obtain ⟨x,hx⟩ := active
      obtain ⟨p,h⟩ := sufficient x hx
      refine ⟨.stop p, fun y hy => h y hy ?_⟩
      simp
    · exact ⟨.stop [],fun x hx => False.elim (active ⟨x,hx⟩)⟩
  | cons q qs ih =>
    let sub (b : Bool) := fun x => D x ∧ read (run step q x) = b
    have branches : ∀ b, ∃ t, ∀ x, sub b x → eval step read t x = goal x := by
      intro b
      apply ih
      intro x hx
      obtain ⟨p,h⟩ := sufficient x hx.1
      refine ⟨p,?_⟩
      intro y hy same
      apply h y hy.1
      intro a mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst a
        exact hx.2.trans hy.2.symm
      · exact same a tail
    obtain ⟨branch,correct⟩ := Classical.axiomOfChoice branches
    -- A dummy read after undo is ignored. It expresses the reversal
    -- as a regular controller step without a separate language feature.
    refine ⟨.ask q (fun b => .ask q.reverse (fun _ => branch b)),?_⟩
    intro x hx
    simp only [eval, rewind step rev]
    exact correct _ x ⟨hx,rfl⟩

-- A closed table provides a finite menu. It suffices to test one
-- representative word for each transformation in that table.
theorem exact (rev : Involutions step) (D : S → Prop) (goal : S → S)
    (menu : List (List A)) (covers : ∀ p, ∃ q ∈ menu, run step p = run step q) :
    (∃ t, ∀ x, D x → eval step read t x = goal x) ↔
    (∀ x, D x → ∃ p, ∀ y, D y → Same step read x y → run step p y = goal y) := by
  constructor
  · rintro ⟨t,h⟩ x _
    obtain ⟨p,w⟩ := collapse step read t x
    exact ⟨p, fun y hy eq => (w y eq).symm.trans (h y hy)⟩
  · intro h
    apply compile step read rev goal menu D
    intro x hx
    obtain ⟨p,w⟩ := h x hx
    refine ⟨p,?_⟩
    intro y hy agreement
    apply w y hy
    intro r
    obtain ⟨q,mem,eq⟩ := covers r
    rw [eq]
    exact agreement q mem
namespace Wires

abbrev S16 := Fin 16
inductive Op where
  | R | A | B | C
  deriving DecidableEq
open Op

def gate (a : Op) (s : S16) : S16 :=
  let k := match a with
    | R => 8 * (s.val / 4 % 2)
    | Op.A => 4 * (s.val / 2 % 2)
    | B => 2 * (s.val % 2)
    | C => 1
  ⟨(s.val ^^^ k) % 16, by omega⟩

def meter (s : S16) := decide (s.val ≥ 8)

theorem reversible : Involutions gate := by
  intro a
  cases a <;> decide

-- Prepare any four-bit state from zero. First set z, y and x
-- to one, copy x if needed, then clear unwanted bits in that order
-- from x down to z. Reversing a preparation resets that known state.
def prepare (s : S16) : List Op :=
  [C,B,Op.A] ++ (if s.val ≥ 8 then [R] else []) ++
  (if s.val / 4 % 2 = 0 then [Op.A] else []) ++
  (if s.val / 2 % 2 = 0 then [B] else []) ++
  (if s.val % 2 = 0 then [C] else [])

theorem prepares : ∀ x, run gate (prepare x) 0 = x := by decide

theorem steer (x y : S16) :
    run gate ((prepare x).reverse ++ prepare y) x = y := by
  have reset : run gate (prepare x).reverse x = 0 := by
    simpa only [prepares] using rewind gate reversible (prepare x) 0
  rw [concat, reset, prepares]

def menu : List (List Op) := [[], [R], [Op.A,R], [B,Op.A,R]]

theorem separates : ∀ x y : S16,
    (∀ q ∈ menu, meter (run gate q x) = meter (run gate q y)) → x = y := by
  simp only [menu, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  decide

-- Consequently every deterministic end-state transformation is
-- implementable with passive meter reads and external controller memory.
theorem universal (goal : S16 → S16) :
    ∃ t, ∀ x, eval gate meter t x = goal x := by
  have enough : ∀ x : S16, True → ∃ p, ∀ y : S16, True →
      (∀ q ∈ menu, meter (run gate q x) = meter (run gate q y)) →
      run gate p y = goal y := by
    intro x _
    refine ⟨(prepare x).reverse ++ prepare (goal x),?_⟩
    intro y _ h
    have e := separates x y h
    subst y
    exact steer x (goal x)
  obtain ⟨t,h⟩ := compile gate meter reversible goal menu (fun _ => True) enough
  exact ⟨t,fun x => h x trivial⟩

end Wires
end Feedback
