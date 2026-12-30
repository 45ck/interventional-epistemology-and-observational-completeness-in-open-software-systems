-------------------------- MODULE Representation --------------------------
EXTENDS Naturals, Sequences, FiniteSets

(* The experiment can reset, play a word of button IDs and query one bit.
   Hidden state is available to the simulator and the checks only. *)
CONSTANT DropOne
ASSUME DropOne \in BOOLEAN
Buttons == {0,1}
Hidden == 0..2
Step(s,a) == IF a = 0 THEN (s+1) % 3 ELSE (3-s) % 3
Read(s) == IF s = 0 THEN 1 ELSE 0

RECURSIVE Play(_,_)
Play(s,w) == IF w = <<>> THEN s ELSE Play(Step(s,Head(w)),Tail(w))
Query(w) == Read(Play(0,w))

(* Learn a state from readings now and after each one-button suffix.
   The access words have length at most two. Testing each outgoing
   button and then each suffix requires words of length at most four. *)
Short == {<<>>} \cup {<<a>> : a \in Buttons}
Access == Short \cup {<<a,b>> : a,b \in Buttons}
Row(w) == <<Query(w), Query(Append(w,0)), Query(Append(w,1))>>
Rows == {Row(w) : w \in Access}
Reset == Row(<<>>)
Rep(r) == CHOOSE w \in Access : Row(w) = r
Button(a) == [r \in Rows |-> Row(Append(Rep(r),a))]
(* DropOne removes a generator only after collecting the same readings. *)
Available == IF DropOne THEN {0} ELSE Buttons
Given == {Button(a) : a \in Available}

(* Independent checks on this finite simulator. Every hidden state is
   reachable and has a different row. The row transition commutes with
   each actual step, so it also predicts beyond the training horizon. *)
Signature(s) == <<Read(s), Read(Step(s,0)), Read(Step(s,1))>>
Decode(r) == CHOOSE s \in Hidden : Signature(s) = r
StateRecovery ==
    /\ {Play(0,w) : w \in Access} = Hidden
    /\ {Signature(s) : s \in Hidden} = Rows
    /\ Cardinality(Rows) = Cardinality(Hidden)
    /\ Cardinality({r[1] : r \in Rows}) = 2
    /\ \A w \in Access, a \in Buttons :
           Button(a)[Row(w)] = Row(Append(w,a))
    /\ \A s \in Hidden, a \in Buttons :
           Button(a)[Signature(s)] = Signature(Step(s,a))

(* Applying g after f acts on every row. Discovery never consults the
   permutation set or the expected number of generators. *)
Id == [r \in Rows |-> r]
Then(f,g) == [r \in Rows |-> g[f[r]]]
Candidates(U) == {b \in SUBSET U : Cardinality(b) <= 2}

VARIABLES testing, basis, seen, expanded
vars == <<testing, basis, seen, expanded>>
Init == /\ testing = FALSE
        /\ basis = Given
        /\ seen = {Id}
        /\ expanded = {}

(* Any pending operation may be expanded. Once all the original effects
   are known, branch over EVERY empty, singleton and unordered pair of
   those effects. Each branch starts again with only the empty word. *)
Expand ==
    \E f \in seen \ expanded :
        /\ seen' = seen \cup {Then(f,g) : g \in basis}
        /\ expanded' = expanded \cup {f}
        /\ UNCHANGED <<testing,basis>>
TryBasis ==
    /\ ~testing /\ expanded = seen
    /\ testing' = TRUE
    /\ basis' \in Candidates(seen)
    /\ seen' = {Id}
    /\ expanded' = {}
Done == testing /\ expanded = seen
Progress == Expand \/ TryBasis
Next == Progress \/ (Done /\ UNCHANGED vars)
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ WF_vars(Progress)
Completes == <>[]Done

(* Compare against every bijection of the observed states. *)
Permutations == {f \in [Rows -> Rows] : {f[r] : r \in Rows} = Rows}
Predictive ==
    /\ StateRecovery
    /\ \A f \in seen, r \in Rows, a \in Buttons :
           Then(f,Button(a))[r] = Signature(Step(Decode(f[r]),a))
Accounting ==
    /\ Id \in seen /\ expanded \subseteq seen /\ seen \subseteq Permutations
    /\ IF testing THEN basis \in Candidates(Permutations) ELSE basis = Given
    /\ \A f \in expanded, g \in basis : Then(f,g) \in seen
    /\ \A t \in seen \ {Id} :
           \E f \in expanded, g \in basis : Then(f,g) = t
AllEffects ==
    (~testing /\ expanded = seen) =>
        /\ seen = Permutations
        /\ Cardinality(seen) = 6

(* Independent finite criterion. A generator set suffices exactly when
   no proper subset containing the identity is closed under its actions.
   Check every subset of the six permutations, regardless of schedule. *)
Closed(C,b) == Id \in C /\ \A f \in C, g \in b : Then(f,g) \in C
Sufficient(b,U) == \A C \in SUBSET U : Closed(C,b) => C = U
Noncommuting(b) == \E f,g \in b : Then(f,g) # Then(g,f)
BasisCount ==
    (~testing /\ expanded = seen) =>
        LET choices == Candidates(seen)
            winners == {b \in choices : Sufficient(b,seen)}
        IN /\ Cardinality(choices) = 22
           /\ Cardinality(winners) = 9
           /\ \A b \in winners : Cardinality(b) = 2
           /\ winners = {b \in choices : Noncommuting(b)}
ExactClosure ==
    Done =>
        /\ Closed(seen,basis)
        /\ \A C \in SUBSET Permutations : Closed(C,basis) => seen \subseteq C
        /\ ((seen = Permutations) <=> Noncommuting(basis))

(* False controls. Even the entire predictive row at reset conflates
   the empty word and button 1. Surrounding each by button 0 gives
   final readings 0 and 1. Without suffixes, states 1 and 2 also merge. *)
ResetEnough ==
    \A f,g \in seen :
        f[Reset] = g[Reset] =>
            \A r \in Rows : f[r] = g[r]
ReadingEnough ==
    \A r,t \in Rows : r[1] = t[1] =>
        \A f \in seen : f[r][1] = f[t][1]
=============================================================================
