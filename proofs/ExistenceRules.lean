import Std

/-!
# What can be inferred before choosing a logic?

Lean supplies the metalanguage, including types, implication and induction.
The object language supplies only a type of names. A name for "existence is
possible" acquires no meaning from being a name. Contexts forget order and
multiplicity. Comparisons below use a common type of names.

The second part takes judgements as nodes, so that a rule discharging an
assumption can have a premise with a different local context. Zero inputs
means zero prior judgements. Other conditions can be encoded in the rule
index. A zero-input rule can therefore carry substantial commitments.
-/

namespace ExistenceRules

universe u v w
variable {F : Type u} {R : Type v}

abbrev Context (F : Type u) := F → Prop
abbrev Consequence (F : Type u) := Context F → F → Prop
abbrev Substitutions (F : Type u) := (F → F) → Prop

def empty : Context F := fun _ => False
def image (s : F → F) (Γ : Context F) : Context F :=
  fun b => ∃ a, Γ a ∧ s a = b

/-- Without restrictions on the consequence relation, even repeating a
premise fails to be valid across the entire class. -/
theorem no_unrestricted_consequence (Γ : Context F) (a : F) :
    ¬ (∀ C : Consequence F, C Γ a) :=
  fun h => h (fun _ _ => False)

/-- Allowed substitutions can, for example, be the endomorphisms of a
formula algebra. We need no assumptions on the collection of maps. -/
structure Structural (σ : Substitutions F) (C : Consequence F) : Prop where
  refl : ∀ Γ a, Γ a → C Γ a
  weaken : ∀ Γ Δ, (∀ a, Γ a → Δ a) → ∀ b, C Γ b → C Δ b
  cut : ∀ Γ Δ, (∀ a, Δ a → C Γ a) → ∀ b, C Δ b → C Γ b
  subst : ∀ s, σ s → ∀ Γ a, C Γ a → C (image s Γ) (s a)

def membership : Consequence F := fun Γ a => Γ a

theorem membership_structural (σ : Substitutions F) :
    Structural σ membership where
  refl _ _ h := h
  weaken _ _ incl := incl
  cut _ _ h := h
  subst _ _ _ a h := ⟨a, h, rfl⟩

/-- The full intersection is computed exactly, including infinite contexts. -/
theorem common_structural_iff (σ : Substitutions F) (Γ : Context F) (a : F) :
    (∀ C : Consequence F, Structural σ C → C Γ a) ↔ Γ a :=
  ⟨fun h => h membership (membership_structural σ), fun h _ hc => hc.refl Γ a h⟩

theorem no_common_theorem (σ : Substitutions F) (a : F) :
    ¬ (∀ C : Consequence F, Structural σ C → C empty a) :=
  (common_structural_iff σ empty a).mp

/-- The dual quantifier has a different problem. Choosing an appropriate
relation can realise *any* substitution-closed set as exactly its theorems. -/
theorem realizable_theorem_sets (σ : Substitutions F) (T : Context F) :
    (∃ C : Consequence F, Structural σ C ∧ ∀ a, C empty a ↔ T a) ↔
      (∀ s, σ s → ∀ a, T a → T (s a)) := by
  constructor
  · rintro ⟨C, hc, exactT⟩ s hs a ha
    have h := hc.subst s hs empty a ((exactT a).mpr ha)
    exact (exactT _).mp (hc.weaken _ empty
      (fun _ ⟨_, he, _⟩ => False.elim he) _ h)
  · intro stable
    refine ⟨fun Γ a => Γ a ∨ T a, ?_, fun _ =>
      ⟨fun h => h.elim False.elim id, Or.inr⟩⟩
    constructor
    · exact fun _ _ h => Or.inl h
    · exact fun _ _ incl a h => h.imp (incl a) id
    · exact fun _ _ d a h => h.elim (d a) Or.inr
    · exact fun s hs _ a h => h.imp (fun ha => ⟨a, ha, rfl⟩) (stable s hs a)

/-- Even two nontrivial relations can select opposite singletons when
substitution fixes the two names. Their semantic interpretation is extra. -/
theorem opposite_selections (σ : Substitutions F) (a b : F) (diff : a ≠ b)
    (fixed : ∀ s, σ s → s a = a ∧ s b = b) :
    ∃ C D : Consequence F, Structural σ C ∧ Structural σ D ∧
      C empty a ∧ ¬ C empty b ∧ D empty b ∧ ¬ D empty a := by
  obtain ⟨C, hc, tc⟩ := (realizable_theorem_sets σ (fun x => x = a)).mpr
    (fun s hs _ h => (congrArg s h).trans (fixed s hs).1)
  obtain ⟨D, hd, td⟩ := (realizable_theorem_sets σ (fun x => x = b)).mpr
    (fun s hs _ h => (congrArg s h).trans (fixed s hs).2)
  exact ⟨C, D, hc, hd, (tc a).mpr rfl, fun h => diff ((tc b).mp h).symm,
    (td b).mpr rfl, fun h => diff ((td a).mp h)⟩

/-- An empty comparison class makes every universal test pass and
supplies no witness for any of the resulting claims. -/
theorem empty_class (K : Consequence F → Prop) (noneAdmitted : ∀ C, ¬ K C)
    (a : F) :
    (∀ C, K C → C empty a) ∧ ¬ (∃ C, K C ∧ C empty a) :=
  ⟨fun C hc => False.elim (noneAdmitted C hc), fun ⟨C, hc, _⟩ => noneAdmitted C hc⟩

/-- Demanding truth preservation for every unconstrained interpretation
permits only conclusions already in the context. -/
theorem unrestricted_soundness_iff (C : Consequence F) :
    (∀ I : F → Prop, ∀ Γ a, C Γ a → (∀ b, Γ b → I b) → I a) ↔
      (∀ Γ a, C Γ a → Γ a) :=
  ⟨fun h Γ a d => h Γ Γ a d (fun _ hb => hb),
   fun h _ Γ a d holds => holds a (h Γ a d)⟩

/-! ## Inductive proof trees with arbitrary branching -/

-- Omit the auxiliary constructor equality lemma, which would use propext.
set_option genInjectivity false in
structure Rules (F : Type u) (R : Type v) where
  slots : R → Type w
  need : (r : R) → slots r → F
  output : R → F

variable (G : Rules.{u,v,w} F R)

inductive Derives (Γ : Context F) : F → Prop where
  | given {a} : Γ a → Derives Γ a
  | fire (r : R) (children : ∀ i, Derives Γ (G.need r i)) : Derives Γ (G.output r)

def Ground (r : R) : Prop := G.slots r → False
def HasGround : Prop := ∃ r, Ground G r
def HasTheorem : Prop := ∃ a, Derives G empty a

theorem ground_proves (Γ : Context F) (r : R) (h : Ground G r) :
    Derives G Γ (G.output r) :=
  .fire r (fun i => False.elim (h i))

/-- Exact negative criterion. With no supplied judgement and no ground rule
there are no derivations. Neither finite branching nor acyclicity is needed. -/
theorem no_derivation_iff (Γ : Context F) :
    (¬ ∃ a, Derives G Γ a) ↔ (¬ ∃ a, Γ a) ∧ ¬ HasGround G := by
  constructor
  · intro noneDerived
    exact ⟨fun ⟨a, h⟩ => noneDerived ⟨a, .given h⟩,
      fun ⟨r, h⟩ => noneDerived ⟨_, ground_proves G Γ r h⟩⟩
  · rintro ⟨noneGiven, noGround⟩ ⟨_, d⟩
    induction d with
    | given h => exact noneGiven ⟨_, h⟩
    | fire r _ ih => exact noGround ⟨r, ih⟩

theorem no_theorem_iff_no_ground :
    ¬ HasTheorem G ↔ ¬ HasGround G :=
  ⟨fun h => ((no_derivation_iff G empty).mp h).2,
   fun h => (no_derivation_iff G empty).mpr ⟨fun ⟨_, ha⟩ => ha, h⟩⟩

/-- In the other direction the preceding equivalence gives double negation. -/
theorem theorem_requires_ground (d : HasTheorem G) : ¬ ¬ HasGround G :=
  fun h => (no_theorem_iff_no_ground G).mpr h d

/-- A direct positive equivalence holds when each rule has either zero
inputs or an inhabited input type. This includes explicit lists of premises. -/
theorem theorem_iff_ground_of_split
    (split : ∀ r, Ground G r ∨ Nonempty (G.slots r)) :
    HasTheorem G ↔ HasGround G := by
  constructor
  · rintro ⟨_, d⟩
    induction d with
    | given h => exact False.elim h
    | fire r _ ih =>
      rcases split r with h | present
      · exact ⟨r, h⟩
      · exact present.elim ih
  · exact fun ⟨r, h⟩ => ⟨_, ground_proves G empty r h⟩

/-- A self-supporting rule for every name. Adding a premise starts a proof,
while the same rule set by itself cannot generate even one theorem. -/
def loops (F : Type u) : Rules.{u,u,0} F F where
  slots _ := Unit
  need a _ := a
  output a := a

theorem cycle_control (Γ : Context F) (a : F) :
    (Derives (loops F) Γ a ↔ Γ a) ∧ ¬ HasTheorem (loops F) := by
  refine ⟨⟨?_, fun h => .given h⟩, (no_theorem_iff_no_ground _).mpr ?_⟩
  · intro h
    induction h with
    | given ha => exact ha
    | fire _ _ ih => exact ih ()
  · exact fun ⟨_, h⟩ => h ()

/-! ## Listing rules and listing their premises are different assumptions -/

/-- With weak excluded middle we can test a finite list for ground rules.
The slots themselves may still be arbitrary types. -/
theorem listed_ground_cases (weak : ∀ P : Prop, ¬ P ∨ ¬ ¬ P) (rs : List R) :
    HasGround G ∨ (∀ r, r ∈ rs → ¬ Ground G r) := by
  induction rs with
  | nil => exact Or.inr (fun _ h => nomatch h)
  | cons r rs ih =>
    rcases weak (Nonempty (G.slots r)) with h | h
    · exact Or.inl ⟨r, fun i => h ⟨i⟩⟩
    · rcases ih with found | absent
      · exact Or.inl found
      · right
        intro b hb g
        cases hb with
        | head => exact h (fun present => present.elim g)
        | tail _ sub => exact absent b sub g

/-- For two fixed rules the possible empty types are indexed by P and ¬P.
The proof tree can be given without settling which of the two is empty. -/
def pair (P : Prop) : Rules.{0,0,0} Unit Bool where
  slots
    | false => PLift P
    | true => PLift (¬ P)
  need _ _ := ()
  output _ := ()

theorem listed_ground_iff_weak_excluded_middle :
    (∀ {A B : Type} (H : Rules.{0,0,0} A B) (rs : List B),
      (∀ r, r ∈ rs) → HasTheorem H → HasGround H) ↔
      (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro extract P
    have cover : ∀ b : Bool, b ∈ [false, true] := by
      intro b
      cases b with
      | false => exact .head _
      | true => exact .tail _ (.head _)
    have d : HasTheorem (pair P) :=
      ⟨_, .fire false (fun p => .fire true (fun np => False.elim (np.down p.down)))⟩
    obtain ⟨r, h⟩ := extract (pair P) _ cover d
    cases r with
    | false => exact Or.inl (fun p => h ⟨p⟩)
    | true => exact Or.inr (fun np => h ⟨np⟩)
  · intro weak A B H rs cover d
    rcases listed_ground_cases H weak rs with found | absent
    · exact found
    · exact False.elim (theorem_requires_ground H d (fun ⟨r, g⟩ => absent r (cover r) g))

/-! ## Unrestricted rule indices -/

/-- A one-judgement test. The root has one slot for each proof of P.
For each such proof there is a separate rule with no slots. -/
def fork (P : Prop) : Rules.{0,0,0} Unit (Option (PLift P)) where
  slots
    | none => PLift P
    | some _ => Empty
  need _ _ := ()
  output _ := ()

/-- The tree has depth at most two, independently of the truth of P. -/
theorem fork_proves (P : Prop) : HasTheorem (fork P) :=
  ⟨_, .fire none (fun p => .fire (some p) (fun e => Empty.elim e))⟩

/-- A ground rule is either the root, witnessing that P has no proof, or
a rule carrying a proof of P in its index. -/
theorem fork_ground_iff (P : Prop) : HasGround (fork P) ↔ P ∨ ¬ P := by
  constructor
  · rintro ⟨r, h⟩
    cases r with
    | none => exact Or.inr (fun p => h ⟨p⟩)
    | some p => exact Or.inl p.down
  · rintro (p | np)
    · exact ⟨some ⟨p⟩, fun e => Empty.elim e⟩
    · exact ⟨none, fun p => np p.down⟩

/-- The unrestricted implication already costs excluded middle for small
types. This concerns existence in Prop, with no algorithm for finding a leaf.
The equivalence itself takes no classical axiom. -/
theorem ground_existence_iff_excluded_middle :
    (∀ {A B : Type} (H : Rules.{0,0,0} A B), HasTheorem H → HasGround H) ↔
      (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · exact fun extract P => (fork_ground_iff P).mp (extract (fork P) (fork_proves P))
  · intro em A B H d
    exact (em (HasGround H)).elim id (fun h => False.elim (theorem_requires_ground H d h))

end ExistenceRules
