import Std

/- A standard assigns a Boolean verdict to every item in a ranked
   situation. Separate changes of name from changes of evidence. -/
namespace CriteriaNeutral

universe u v w
variable {I : Type u} {S : Type v} {T : S → Type w}

structure Rename (I : Type u) where
  send : I → I
  back : I → I
  undo : ∀ i, back (send i) = i
  redo : ∀ i, send (back i) = i

def unchanged (I : Type u) : Rename I :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- Each shape is an ordered list of nonempty tier sizes in the
    application. T s indexes its tiers. Positions are assigned tiers
    before the items are named. rep gives one position in each tier. -/
structure Layout (I : Type u) (T : S → Type w) where
  tier : ∀ s, I → T s
  rep : ∀ s, T s → I
  section_ok : ∀ s t, tier s (rep s t) = t

abbrev Standard (S : Type v) (I : Type u) := S → Rename I → I → Bool
abbrev Table (T : S → Type w) := ∀ s, T s → Bool

variable (d : Layout I T)
def Neutral (j : Standard S I) :=
  ∀ s (p q f : Rename I), (∀ i, d.tier s (q.back (f.send i)) = d.tier s (p.back i)) →
    ∀ i, j s q (f.send i) = j s p i

def encode (j : Standard S I) : Table T :=
  fun s t => j s (unchanged I) (d.rep s t)
def read (h : Table T) : Standard S I :=
  fun s p x => h s (d.tier s (p.back x))

theorem read_neutral (h : Table T) : Neutral d (read d h) :=
  fun s _ _ _ same x => congrArg (h s) (same x)

theorem encode_read (h : Table T) (s : S) (t : T s) :
    encode d (read d h) s t = h s t :=
  congrArg (h s) (d.section_ok s t)

section
variable [DecidableEq I]

private def exchange (a b x : I) := if x = a then b else if x = b then a else x

private theorem involution (a b x : I) : exchange a b (exchange a b x) = x := by
  have left : exchange a b a = b := if_pos rfl
  have right : exchange a b b = a := by
    by_cases h : b = a
    · subst b
      exact left
    · exact (if_neg h).trans (if_pos rfl)
  by_cases ha : x = a
  · subst x
    exact (congrArg (exchange a b) left).trans right
  by_cases hb : x = b
  · subst x
    exact (congrArg (exchange a b) right).trans left
  have fixed : exchange a b x = x := (if_neg ha).trans (if_neg hb)
  exact (congrArg (exchange a b) fixed).trans fixed

private theorem exchange_tier (s : S) (a b : I) (same : d.tier s a = d.tier s b)
    (x : I) : d.tier s (exchange a b x) = d.tier s x := by
  unfold exchange
  split
  · subst x
    exact same.symm
  split
  · subst x
    exact same
  · rfl

include d in
theorem read_encode (j : Standard S I) (neutral : Neutral d j) (s : S) (p : Rename I) (x : I) :
    read d (encode d j) s p x = j s p x := by
  let b := d.rep s (d.tier s (p.back x))
  let e := exchange (p.back x) b
  let f : Rename I :=
    ⟨fun i => e (p.back i), fun i => p.send (e i),
     fun i => (congrArg p.send (involution _ _ _)).trans (p.redo i),
     fun i => (congrArg e (p.undo (e i))).trans (involution _ _ _)⟩
  have same := neutral s p (unchanged I) f
    (fun i => exchange_tier d s (p.back x) b (d.section_ok s _).symm (p.back i)) x
  have hit : f.send x = b := by
    change exchange (p.back x) b (p.back x) = b
    exact if_pos rfl
  rw [hit] at same
  exact same

theorem neutral_iff (j : Standard S I) :
    Neutral d j ↔ ∃ h : Table T, ∀ s p x, read d h s p x = j s p x := by
  constructor
  · exact fun n => ⟨encode d j, read_encode d j n⟩
  · rintro ⟨h,agree⟩ s p q f moves x
    exact (agree _ _ _).symm.trans ((read_neutral d h s p q f moves x).trans (agree _ _ _))

end
/- A family of tests closed under complement cannot decide a single
   verdict, even when one admissible standard has been exhibited. -/
def flip (j : Standard S I) : Standard S I := fun s p i => !(j s p i)
theorem flip_neutral {j : Standard S I} (h : Neutral d j) : Neutral d (flip j) :=
  fun s p q f same i => congrArg Bool.not (h s p q f same i)

theorem no_forced_verdict (allows : Standard S I → Prop)
    (closed : ∀ j, allows j → allows (flip j)) (j : Standard S I) (ok : allows j)
    (s : S) (p : Rename I) (x : I) :
    ¬ ∃ b, ∀ k, allows k → k s p x = b := by
  rintro ⟨b,all⟩
  have eq : (!(j s p x)) = j s p x := (all _ (closed j ok)).trans (all j ok).symm
  cases val : j s p x <;> rw [val] at eq <;> cases eq

theorem neutral_undecided (s : S) (p : Rename I) (x : I) :
    ¬ ∃ b, ∀ k, Neutral d k → k s p x = b :=
  no_forced_verdict (Neutral d) (fun _ => flip_neutral d) (read d (fun _ _ => false))
    (read_neutral d _) s p x

end CriteriaNeutral
