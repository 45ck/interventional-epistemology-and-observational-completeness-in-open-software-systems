----------------------------- MODULE Synthesis -----------------------------
EXTENDS Naturals, FiniteSets, Sequences

(* A state is one breadth-first layer of the program search. A node of the
   search is a transformation on ALL input values of (m, x, y, z).
   Ten bits, numbered 1..10, encode its four output rows, in order:
     m' = m + [1]x + [2]y + [3]z + [4]
     x' = x + [5]y + [6]z + [7]
     y' = y + [8]z + [9]
     z' = z + [10]
   Arithmetic is modulo 2. Zero input and the four unit inputs recover
   every coefficient. Distinct tuples therefore denote distinct maps.
   No wire is assumed to start at zero. *)

CONSTANT OmitC
ASSUME OmitC \in BOOLEAN

Bit == 0..1
Rows == [1..10 -> Bit]
Inputs == [1..4 -> Bit]
Id == [i \in 1..10 |-> 0]
SeeZ == [Id EXCEPT ![3] = 1]
FlipX == [Id EXCEPT ![7] = 1]
Ops == IF OmitC THEN {"R", "A", "B"} ELSE {"R", "A", "B", "C"}

(* Appending a primitive adds the current row of the source wire. *)
AppendOp(t, op) ==
    CASE op = "R" -> [t EXCEPT ![1] = 1 - @, ![2] = (@ + t[5]) % 2,
                               ![3] = (@ + t[6]) % 2, ![4] = (@ + t[7]) % 2]
      [] op = "A" -> [t EXCEPT ![5] = 1 - @, ![6] = (@ + t[8]) % 2,
                               ![7] = (@ + t[9]) % 2]
      [] op = "B" -> [t EXCEPT ![8] = 1 - @, ![9] = (@ + t[10]) % 2]
      [] op = "C" -> [t EXCEPT ![10] = 1 - @]

(* Independent concrete semantics for the coefficient-update test. *)
Eval(t, s) ==
    <<(s[1] + t[1]*s[2] + t[2]*s[3] + t[3]*s[4] + t[4]) % 2,
      (s[2] + t[5]*s[3] + t[6]*s[4] + t[7]) % 2,
      (s[3] + t[8]*s[4] + t[9]) % 2,
      (s[4] + t[10]) % 2>>

Execute(s, op) ==
    CASE op = "R" -> [s EXCEPT ![1] = (@ + s[2]) % 2]
      [] op = "A" -> [s EXCEPT ![2] = (@ + s[3]) % 2]
      [] op = "B" -> [s EXCEPT ![3] = (@ + s[4]) % 2]
      [] op = "C" -> [s EXCEPT ![4] = 1 - @]

NextLayer(layer, seen) ==
    {AppendOp(t, op) : t \in layer, op \in Ops} \ seen

VARIABLES frontier, visited, sizes
vars == <<frontier, visited, sizes>>

Init ==
    /\ frontier = {Id}
    /\ visited = {Id}
    /\ sizes = <<1>>

Done == frontier = {}
Expand ==
    /\ ~Done
    /\ LET fresh == NextLayer(frontier, visited)
       IN /\ frontier' = fresh
          /\ visited' = visited \cup fresh
          /\ sizes' = Append(sizes, Cardinality(fresh))

Next == Expand \/ (Done /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Expand)
Completes == <>[]Done

WellFormed ==
    /\ frontier \subseteq visited
    /\ visited \subseteq Rows
    /\ sizes[Len(sizes)] = Cardinality(frontier)
    /\ Len(sizes) <= Cardinality(Rows) + 1

Semantics ==
    \A t \in frontier, op \in Ops, s \in Inputs :
        Eval(AppendOp(t, op), s) = Execute(Eval(t, s), op)

(* Compare closure with the entire candidate family, independently of
   how the search finds its programs. Removing C removes every offset. *)
Linear == {t \in Rows : t[4] = 0 /\ t[7] = 0 /\ t[9] = 0 /\ t[10] = 0}
Complete == Done => visited = Rows
LinearOnly == Done => visited = Linear
Closed == Done => NextLayer(visited, visited) = {}

(* The initial state is depth zero. A newly reached transformation has
   a shortest word of length Len(sizes)-1. The final empty layer is stored
   explicitly. Expected depths and words are assertions only. *)
LayerCounts ==
    Done => sizes = <<1,4,9,18,33,56,88,122,155,190,193,122,33,0>>

FirstHits ==
    LET eighth == Len(sizes) = 9
    IN /\ (SeeZ \in frontier) <=> eighth
       /\ (FlipX \in frontier) <=> eighth

RECURSIVE Program(_)
Program(word) ==
    IF Len(word) = 0 THEN Id
    ELSE AppendOp(Program(SubSeq(word, 1, Len(word)-1)), word[Len(word)])

Witnesses ==
    /\ Program(<<"B","A","R","A","B","A","R","A">>) = SeeZ
    /\ Program(<<"C","B","A","B","C","B","A","B">>) = FlipX

(* Intentional false claim. Letting A act preserves the current meter,
   but a subsequent R distinguishes A from the empty program. *)
Meter(t) == SubSeq(t, 1, 4)
MeterProjection ==
    \A t \in frontier :
        Meter(t) = Meter(Id) => Meter(AppendOp(t, "R")) = Meter(AppendOp(Id, "R"))
=============================================================================
