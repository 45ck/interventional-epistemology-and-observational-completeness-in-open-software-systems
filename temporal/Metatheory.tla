--------------------------- MODULE Metatheory ---------------------------
EXTENDS Naturals, FiniteSets, Sequences

(* A query supplies a set of trusted assumptions. A table is the family
   of sets under which a single claim is accepted. The learner sees only
   its yes and no records. The other tables are used by the checker. *)
CONSTANT Mode
ASSUME Mode \in {"target", "all", "hidden", "offClass", "deletion", "first"}
Trust == {"A","B","C"}
Queries == SUBSET Trust
Target == {q \in Queries : "A" \in q /\ ("B" \in q \/ "C" \in q)}
Tables == {f \in SUBSET Queries :
              \A s \in f, t \in Queries : s \subseteq t => t \in f}
Oracles == CASE Mode = "all" -> Tables
             [] Mode = "offClass" -> {Target \ {Trust}}
             [] OTHER -> {Target}
Deletions == {Trust \ {a} : a \in Trust}
Panel == IF Mode = "deletion" THEN Deletions \cup {Trust} ELSE Queries

Up(Y) == {q \in Queries : \E s \in Y : s \subseteq q}
Down(N) == {q \in Queries : \E s \in N : q \subseteq s}
Minimal(F) == {s \in F : \A t \in F : t \subseteq s => t = s}
(* No successful support means no necessity claim. *)
Essential(F) == {a \in Trust : F # {} /\ \A s \in F : a \in s}
Fits(Y,N) == {f \in Tables : Y \subseteq f /\ N \cap f = {}}

VARIABLES oracle, yes, no
vars == <<oracle,yes,no>>
Init == /\ oracle \in Oracles /\ yes = {} /\ no = {}

(* Hidden control: D is present on every trial. Replay a proposed proof
   with just its declared assumptions to expose the omitted dependency. *)
Accepts(s) == s \cap Trust \in oracle /\ (Mode # "hidden" \/ "D" \in s)
Reply(q) == Accepts(IF Mode = "hidden" THEN q \cup {"D"} ELSE q)
Open == Panel \ (Up(yes) \cup Down(no))
Done == Open = {} \/ (Mode = "first" /\ yes # {})
Ask ==
    /\ ~Done
    /\ UNCHANGED oracle
    /\ \E q \in Open :
         IF Reply(q) THEN yes' = yes \cup {q} /\ no' = no
                     ELSE no' = no \cup {q} /\ yes' = yes
Next == Ask \/ UNCHANGED vars
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ WF_vars(Ask)
Completes == <>[]Done

(* Compare every inference at every prefix with both the full response
   table and the intersection of all monotone completions. *)
Sound == /\ yes \cup no \subseteq Panel
         /\ Up(yes) \subseteq oracle /\ Down(no) \cap oracle = {}
ExactInference ==
    LET live == Fits(yes,no)
    IN /\ live # {}
       /\ Up(yes) = {s \in Queries : \A f \in live : s \in f}
       /\ Down(no) = {s \in Queries : \A f \in live : s \notin f}

(* Recover supports from actual positive trials, then compare them with
   exhaustive minimisation. Check necessity independently by omitting
   one assumption from the full set. This second check alone is weaker. *)
AllSupports == Done => Minimal(yes) = Minimal(oracle)
Essentials == Done => Essential(Minimal(yes)) =
    {a \in Trust : oracle # {} /\ (Trust \ {a}) \notin oracle}
NoFalseCertificate == Done =>
    /\ Fits(yes,no) = {Up(yes)}
    /\ \A s \in Queries : (s \in Up(yes)) = Accepts(s)
Bounds == Done /\ oracle = Target => Cardinality(yes \cup no) \in 4..8

(* Check that the target's bounds are attained by legal query orders. *)
Witness(w) ==
    LET asked(i) == {w[j] : j \in 1..i}
        free(i) == Queries \ (Up(asked(i) \cap Target) \cup Down(asked(i) \ Target))
    IN /\ \A i \in 1..Len(w) : w[i] \in free(i-1)
       /\ free(Len(w)) = {}
Census == yes = {} /\ no = {} =>
    /\ Cardinality(Tables) = 20
    /\ Target \in Tables
    /\ Minimal(Target) = {{"A","B"},{"A","C"}} /\ Essential(Target) = {"A"}
    /\ Fits(Deletions \cap Target, Deletions \ Target) = {Target, Up({{"A"}})}
    /\ Witness(<<{"A","B"},{"A","C"},{"A"},{"B","C"}>>)
    /\ Witness(<<{},{"B"},{"C"},{"A"},{"B","C"},Trust,{"A","B"},{"A","C"}>>)
=============================================================================
