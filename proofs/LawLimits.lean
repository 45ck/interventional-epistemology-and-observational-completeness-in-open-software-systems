import Std

/- A policy can select each integer experiment from the preceding answers.
   Every realised path terminates. There is no common budget hypothesis.
   The logged transcript records both the inputs and the responses. -/
namespace LawLimits

abbrev Law := Int → Int → Int

inductive Polynomial : Law → Prop where
  | constant (c : Int) : Polynomial (fun _ _ => c)
  | position : Polynomial (fun x _ => x)
  | velocity : Polynomial (fun _ v => v)
  | add {f g} : Polynomial f → Polynomial g → Polynomial (fun x v => f x v + g x v)
  | mul {f g} : Polynomial f → Polynomial g → Polynomial (fun x v => f x v * g x v)

structure Trial where
  x : Int
  v : Int
  observed : Int

inductive Policy (Answer : Type) where
  | stop (answer : Answer)
  | ask (x v : Int) (next : Int → Policy Answer)

variable {Answer : Type}

def run (f : Law) : Policy Answer → List Trial × Answer
  | .stop a => ([], a)
  | .ask x v next =>
    let tail := run f (next (f x v))
    (⟨x,v,f x v⟩ :: tail.1, tail.2)

def positions (f : Law) (p : Policy Answer) : List Int :=
  (run f p).1.map Trial.x

-- Matching the visited columns of the original run suffices. The rival
-- cannot induce a different next experiment by changing an unseen answer.
theorem replay (p : Policy Answer) (f g : Law)
    (agree : ∀ x ∈ positions f p, ∀ v, f x v = g x v) :
    run f p = run g p := by
  induction p with
  | stop _ => rfl
  | ask x v next ih =>
    change ∀ t ∈ x :: positions f (next (f x v)), ∀ u, f t u = g t u at agree
    have same := agree x (by simp) v
    have tail := ih (f x v) (fun t h u => agree t (List.mem_cons_of_mem _ h) u)
    rw [run,run,← same,tail]

-- The product over visited positions is a polynomial of finite degree.
-- Repeated and negative positions are allowed. With no visits it is one.
def product : List Int → Int → Int
  | [], _ => 1
  | a :: rest, x => (x + (-a)) * product rest x

theorem product_polynomial (xs : List Int) :
    Polynomial (fun x _ => product xs x) := by
  induction xs with
  | nil => exact .constant 1
  | cons a rest ih => exact .mul (.add .position (.constant (-a))) ih

theorem roots (xs : List Int) (x : Int) :
    product xs x = 0 ↔ x ∈ xs := by
  induction xs with
  | nil => simp [product]
  | cons a rest ih =>
    rw [product, Int.mul_eq_zero, ih, List.mem_cons]
    have linear : x + (-a) = 0 ↔ x = a := by omega
    rw [linear]

def above : List Int → Int
  | [] => 0
  | a :: rest => max (a+1) (above rest)

theorem strictly_above (xs : List Int) : ∀ x ∈ xs, x < above xs := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    intro x hx
    rw [above]
    rcases List.mem_cons.mp hx with h | h
    · omega
    · have rh := ih x h
      omega

def rival (f : Law) (p : Policy Answer) : Law :=
  fun x v => f x v + product (positions f p) x

theorem adaptive_rival (p : Policy Answer) (f : Law) :
    run f p = run (rival f p) p ∧
    (Polynomial f → Polynomial (rival f p)) ∧
    (∀ v, f (above (positions f p)) v ≠ rival f p (above (positions f p)) v) := by
  refine ⟨replay p f _ ?_, fun hf => .add hf (product_polynomial _), ?_⟩
  · intro x hx v
    unfold rival
    rw [(roots _ _).mpr hx, Int.add_zero]
  · intro v eq
    let xs := positions f p
    have zero : product xs (above xs) = 0 := by
      change f (above xs) v = f (above xs) v + product xs (above xs) at eq
      omega
    have h := strictly_above xs _ ((roots _ _).mp zero)
    omega

-- An arbitrary candidate can be an input to the design of the policy.
-- A sound approval rule for all polynomial laws cannot approve even
-- a true polynomial candidate after finitely many exact observations.
theorem no_sound_approval (p : Policy Bool) (f : Law) (hf : Polynomial f)
    (sound : ∀ g, Polynomial g → (run g p).2 = true → g = f) :
    (run f p).2 = false := by
  obtain ⟨log,poly,diff⟩ := adaptive_rival p f
  cases result : (run f p).2 with
  | false => rfl
  | true =>
    have equal := sound (rival f p) (poly hf) (by rw [← log]; exact result)
    exact False.elim (diff 0 (by rw [equal]))

theorem no_identifier (p : Policy Law) :
    ¬ ∀ f, Polynomial f → (run f p).2 = f := by
  intro identifies
  let z : Law := fun _ _ => 0
  have poly : Polynomial z := .constant 0
  obtain ⟨log,other,diff⟩ := adaptive_rival p z
  have equal : z = rival z p := by
    calc
      z = (run z p).2 := (identifies z poly).symm
      _ = (run (rival z p) p).2 := congrArg Prod.snd log
      _ = rival z p := identifies _ (other poly)
  exact diff 0 (congrFun (congrFun equal _) _)

-- A separate ambiguity survives even unbounded observation at a
-- fixed cadence. These are discrete updates, with two ticks per sample.
def sampled (step : Int → Int) : Nat → Int → Int
  | 0, x => x
  | n+1, x => step (step (sampled step n x))

theorem cadence_alias :
    ∃ f g : Int → Int, f 1 ≠ g 1 ∧ ∀ n x, sampled f n x = sampled g n x := by
  refine ⟨id, fun x => -x, by decide, ?_⟩
  intro n x
  induction n with
  | zero => rfl
  | succ n ih => simp only [sampled,id,Int.neg_neg,ih]

end LawLimits
