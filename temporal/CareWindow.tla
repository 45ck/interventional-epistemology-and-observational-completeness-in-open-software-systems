----------------------------- MODULE CareWindow -----------------------------
EXTENDS Naturals, FiniteSets

(* A and B can both work. One must stay home if the goal changes.
   Each truthful report arrives at or before its known bound unless a
   loss is allowed for that carer. A missing delivery has stamp 3, after
   the last modelled tick. The recorded observer never sees the stamp. *)
CONSTANT EarlyCommit
ASSUME EarlyCommit \in BOOLEAN

Workers == {"A", "B"}
Ticks == 0..2
Other(c) == IF c = "A" THEN "B" ELSE "A"

VARIABLES bound, loss, cut, funded, revised, carer, stamp, tick, seen, phase, answer
fixed == <<bound, loss, cut, funded, revised, carer, stamp>>
vars == <<fixed, tick, seen, phase, answer>>

Possible(c) == (0..bound[c]) \cup (IF c \in loss THEN {3} ELSE {})
Init ==
  /\ bound \in [Workers -> Ticks]
  /\ loss \in SUBSET Workers
  /\ cut \in Ticks
  /\ funded \in BOOLEAN
  /\ revised \in BOOLEAN
  /\ carer \in Workers
  /\ stamp \in Possible(carer)
  /\ tick = 0
  /\ seen = "silent"
  /\ phase = "receive"
  /\ answer = "pending"

Receive ==
  /\ phase = "receive"
  /\ seen' = IF tick = stamp THEN carer ELSE seen
  /\ phase' = IF tick = cut THEN "commit" ELSE "receive"
  /\ tick' = IF tick = cut THEN tick ELSE tick + 1
  /\ UNCHANGED <<fixed, answer>>

(* This policy uses the delivery contract, the visible log and today's
   goal. It has no access to the actual carer or the hidden stamp. *)
Guaranteed(c) == c \notin loss /\ bound[c] <= cut
Choose ==
  IF ~funded THEN "no_fare"
  ELSE IF ~revised THEN "A"
  ELSE IF seen \in Workers THEN Other(seen)
  ELSE IF Guaranteed("A") THEN "A"
  ELSE IF Guaranteed("B") THEN "B"
  ELSE "unknown"

Commit ==
  /\ phase = "commit" \/ (EarlyCommit /\ phase = "receive" /\ tick = cut)
  /\ answer' = Choose
  /\ phase' = "done"
  /\ UNCHANGED <<fixed, tick, seen>>

Next == Receive \/ Commit \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Receive \/ Commit)

(* Enumerate compatible histories independently of the policy. *)
Compatible == {c \in Workers : \E s \in Possible(c) :
                 (IF s <= cut THEN c ELSE "silent") = seen}

DispatchSafe ==
  phase = "done" /\ answer \in Workers => funded /\ (~revised \/ answer # carer)
EvidenceExact ==
  phase = "done" =>
    /\ carer \in Compatible
    /\ (answer = "no_fare") = ~funded
    /\ (answer = "unknown") = (funded /\ revised /\ Cardinality(Compatible) > 1)
    /\ (answer \in Workers) = (funded /\ (~revised \/ Cardinality(Compatible) = 1))
Completes == <> (phase = "done")
=============================================================================
