--------------------------- MODULE Foundations ---------------------------
EXTENDS Naturals, FiniteSets, Sequences

(* Three named sentences. A question <<P,c>> asks whether c follows from
   the SET P. Reflexive questions have a fixed yes answer and cannot split
   the candidates. No sentence order, multiplicity or connective is given. *)
CONSTANTS TheoremsOnly, DropOne
ASSUME /\ TheoremsOnly \in BOOLEAN /\ DropOne \in BOOLEAN
Sentences == 1..3
Contexts == SUBSET Sentences
Questions == {q \in Contexts \X Sentences : q[2] \notin q[1]}
Theorems == {q \in Questions : q[1] = {}}
Allowed == IF TheoremsOnly THEN Theorems ELSE Questions

(* Each candidate is the family of fixed points of a closure operator.
   Finite intersections suffice since the entire set is a fixed point. *)
Families ==
    {F \in SUBSET Contexts :
        Sentences \in F /\ \A X,Y \in F : X \cap Y \in F}
Holds(X,q) == q[1] \subseteq X => q[2] \in X
Entails(F,q) == \A X \in F : Holds(X,q)
Theory == [F \in Families |-> {q \in Questions : Entails(F,q)}]

(* The hidden family supplies one truthful bit per experiment.
   No theorem follows from nothing. Every nonempty context entails all. *)
Target == {{}, Sentences}
Reply(q) == Entails(Target,q)
Fits(H) == {F \in Families : Theory[F] \cap H = {q \in H : Reply(q)}}
Census ==
    /\ Cardinality(Families) = 61
    /\ Cardinality(Questions) = 12
    /\ Target \in Families
    /\ Theory[Target] = Questions \ Theorems
    /\ Cardinality({Theory[F] : F \in Families}) = Cardinality(Families)
    /\ Cardinality(Fits(Theorems)) = 45
    /\ Contexts \in Fits(Theorems) /\ Theory[Contexts] = {}

(* Select any question on which two survivors disagree. Filtering uses
   only the answer to that question. Histories merge only if their sets
   of questions and their sets of surviving families coincide. *)
VARIABLES asked, live
vars == <<asked,live>>
Init == /\ asked = {} /\ live = Families
Yes == [q \in Questions |-> {F \in Families : q \in Theory[F]}]
Separates(S,q) == S \cap Yes[q] # {} /\ S \ Yes[q] # {}
Keep(S,q) == IF Reply(q) THEN S \cap Yes[q] ELSE S \ Yes[q]
Ask ==
    \E q \in Allowed \ asked :
        /\ Separates(live,q)
        /\ asked' = asked \cup {q}
        /\ LET left == Keep(live,q)
           IN IF DropOne /\ Cardinality(left) > 1
              THEN \E victim \in left \ {Target} : live' = left \ {victim}
              ELSE live' = left

(* Weak fairness applies to making progress, without choosing an order
   or requiring every possible question. Stuttering is always legal. *)
Next == Ask \/ UNCHANGED vars
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ WF_vars(Ask)
Identifies == <>[](live = {Target})
Sound == asked \subseteq Allowed /\ Target \in live /\ live \subseteq Fits(asked)
NoLostAlternatives == Fits(asked) \subseteq live
Bounds == live = {Target} => Cardinality(asked) \in 4..9

(* Witnesses that both query bounds are attained. Check every prefix
   including the requirement that each next question still separates. *)
Witness(w) ==
    LET prefix(i) == {w[j] : j \in 1..i}
    IN /\ Fits(prefix(Len(w))) = {Target}
       /\ \A i \in 1..Len(w) : Separates(Fits(prefix(i-1)),w[i])
Endpoints ==
    /\ Witness(<< <<{},1>>, <<{1},2>>, <<{2},3>>, <<{3},1>> >>)
    /\ Witness(<< <<{},1>>, <<{},2>>, <<{},3>>, <<{1,2},3>>, <<{1},3>>,
                  <<{1},2>>, <<{2},3>>, <<{2},1>>, <<{3},1>> >>)

(* A rule is an implication with one conclusion. A basis presents the
   identified logic exactly if its models are exactly the fixed points.
   Search all 2^12 subsets, including rules with empty premises. The two
   named cycles are independent expectations, never used to prune. *)
Models(B) == {X \in Contexts : \A q \in B : Holds(X,q)}
Presentations(F) == {B \in SUBSET Questions : Models(B) = F}
Smallest(S) == {B \in S : \A R \in S : Cardinality(B) <= Cardinality(R)}
Minima == Smallest(Presentations(Target))
Clockwise == {<<{1},2>>, <<{2},3>>, <<{3},1>>}
Counterclockwise == {<<{1},3>>, <<{3},2>>, <<{2},1>>}
BasisFacts ==
    /\ {Models(B) : B \in SUBSET Questions} = Families
    /\ Smallest(Presentations(Contexts)) = {{}}
    /\ Cardinality(Presentations(Target)) = 180
    /\ Minima = {Clockwise,Counterclockwise}
    /\ \A B \in Minima : Cardinality(B) = 3

(* These finite checks are independent of the current transcript.
   Run them at the initial state, before testing the learner's actions. *)
FiniteChecks == asked = {} => (Census /\ Endpoints /\ BasisFacts)
(* False control. Identifying a consequence relation need not identify
   which minimum set of rules was originally used to present it. *)
UniqueBasis == live = {Target} => Cardinality(Minima) = 1
=============================================================================
