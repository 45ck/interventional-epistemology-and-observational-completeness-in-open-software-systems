----------------------------- MODULE Distinction -----------------------------
EXTENDS Naturals, FiniteSets

(* A name is a position in the evidence. Its denotation may coincide
   with that of any other name. Values 0, 1, 2 mean unknown, true, false.
   One fixed binary relation is used for every observation. *)
CONSTANT Mode
ASSUME Mode \in {"target", "controls", "all", "missing"}
Names == 1..3
Cells == Names \X Names
Pairs == {c \in Cells : c[1] < c[2]}
Tables == [Cells -> 0..2]
Blank == [c \in Cells |-> 0]
Only == [Blank EXCEPT ![<<1,1>>] = 1]
Target == [Only EXCEPT ![<<2,3>>] = 2]
Fixed == [Only EXCEPT ![<<1,2>>] = 2]
Reverse == [Blank EXCEPT ![<<1,2>>] = 1, ![<<2,1>>] = 2]
AllThree == [Fixed EXCEPT ![<<1,3>>] = 2, ![<<2,2>>] = 1, ![<<2,3>>] = 2]
Inputs == CASE Mode = "all" -> Tables
            [] Mode = "controls" -> {Blank, Only, Target, Fixed, Reverse, AllThree}
            [] Mode = "missing" -> {Only}
            [] OTHER -> {Target}

(* Each block is labelled by its least name. These conditions select
   one representative per partition from all 27 assignments. *)
Partitions == {p \in [Names -> Names] :
                 \A i \in Names : p[i] <= i /\ p[p[i]] = p[i]}
One == <<1,1,1>>
Separate == <<1,2,3>>
Image(p,cs) == {<<p[c[1]],p[c[2]]>> : c \in cs}

VARIABLES table, tried, accepted
vars == <<table, tried, accepted>>
Init == /\ table \in Inputs /\ tried = {} /\ accepted = {}
Marked(v) == {c \in Cells : table[c] = v}
Passes(p) == Image(p,Marked(1)) \cap Image(p,Marked(2)) = {}
Done == tried = Partitions

(* Run every inspection order on the target and controls. A single
   order per table keeps the exhaustive input sweep small. *)
Pending == Partitions \ tried
Options == IF Mode = "all" THEN {CHOOSE p \in Pending : TRUE} ELSE Pending
Inspect ==
    /\ ~Done
    /\ UNCHANGED table
    /\ \E p \in Options :
         /\ tried' = tried \cup {p}
         /\ accepted' = IF Passes(p) THEN accepted \cup {p} ELSE accepted
Next == Inspect \/ (Done /\ UNCHANGED vars)
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ WF_vars(Inspect)
Completes == <>[]Done

(* Independent semantics. Complete the table on names by choosing
   which unknown cells hold. A completion denotes a relation on blocks
   precisely when aliases have identical rows and identical columns.
   The checker never calls Passes or maps cells to pairs of labels. *)
Realizable(p) ==
    \E extra \in SUBSET Marked(0) :
        LET r == Marked(1) \cup extra
        IN \A i,k \in Names :
              /\ (<<i,k>> \in r) = (<<p[i],k>> \in r)
              /\ (<<k,i>> \in r) = (<<k,p[i]>> \in r)

Forced == {c \in Pairs : \A p \in accepted : p[c[1]] # p[c[2]]}
Accounting == accepted \subseteq tried /\ tried \subseteq Partitions
ExactTrials == Done => accepted = {p \in Partitions : Realizable(p)}

(* When opposing cells differ in both positions and involve all three
   names, a single pairwise identification cannot collapse them.
   Generate the candidate family with one sign at a single cell and
   the other sign on a nonempty subset of its neighbours. Test the
   converse against the search result for every input table. *)
Neighbours(c) == {d \in Cells : /\ c[1] # d[1] /\ c[2] # d[2]
                                 /\ {c[1],c[2],d[1],d[2]} = Names}
Stars(c,v) == {[d \in Cells |-> IF d = c THEN v ELSE IF d \in S THEN 3-v ELSE 0]
               : S \in (SUBSET Neighbours(c)) \ {{}}}
Ambiguous == UNION {Stars(c,v) : c \in Cells, v \in 1..2}
Census == tried = {} =>
    /\ Cardinality(Tables) = 19683
    /\ Partitions = {One, <<1,1,3>>, <<1,2,1>>, <<1,2,2>>, Separate}
    /\ Cardinality(Ambiguous) = 78
    /\ Ambiguous \subseteq Tables
Bounds == Done =>
    /\ Separate \in accepted
    /\ (One \in accepted) = (Marked(1) = {} \/ Marked(2) = {})
    /\ (accepted = {Separate}) = (Forced = Pairs)
    /\ (One \notin accepted /\ Forced = {}) = (table \in Ambiguous)
    /\ (One \notin accepted /\ Forced = {}) =>
          /\ accepted = Partitions \ {One}
          /\ Cardinality(Marked(1)) = 1 \/ Cardinality(Marked(2)) = 1
          /\ Cardinality(Marked(1) \cup Marked(2)) <= 4
Controls == Done =>
    /\ table \in {Blank, Only} => accepted = Partitions
    /\ table = Target => accepted = Partitions \ {One} /\ Forced = {}
    /\ table \in {Fixed, Reverse} => Forced = {<<1,2>>} /\ Cardinality(accepted) = 3
    /\ table = AllThree => accepted = {Separate}

(* Deliberately false controls for three distinct inference errors. *)
UniqueNames == Done => accepted = {Separate}
FixedPair == Done /\ One \notin accepted => Forced # {}
MissingIsFalse == Done /\ table = Only => One \notin accepted
=============================================================================
