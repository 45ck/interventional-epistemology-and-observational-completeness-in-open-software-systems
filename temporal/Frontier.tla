---------------------------- MODULE Frontier ----------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS Mode, Prune
ASSUME /\ Mode \in {"baseline", "isolated", "linked"}
       /\ Prune \in BOOLEAN

(* The fixture defines the ground truth for checking. The traversal starts
   with one handle. Only an inspection can reveal additional handles.
   Each inspection returns one column of readings over the trial panel.
   unresolved stores unordered case pairs, represented smaller index first. *)
Worlds == IF Mode = "baseline" THEN 0..7 ELSE 0..15
Pairs == {p \in Worlds \X Worlds : p[1] < p[2]}
Base == {41, 73, 19, 88}
Handles == IF Mode = "baseline" THEN Base ELSE Base \cup {52}

Links(h) ==
  CASE h = 41 -> {73, 19}
    [] h = 73 -> {88}
    [] h = 19 -> {41}
    [] h = 88 -> IF Mode = "linked" THEN {73, 52} ELSE {73}
    [] h = 52 -> {}

Read(h, w) ==
  CASE h \in {41, 73} -> w % 2
    [] h = 19 -> (w \div 2) % 2
    [] h = 88 -> (w \div 4) % 2
    [] h = 52 -> (w \div 8) % 2

SameAt(p, h) == Read(h, p[1]) = Read(h, p[2])

VARIABLES inspected, pending, unresolved
vars == <<inspected, pending, unresolved>>

Init ==
  /\ inspected = {}
  /\ pending = {41}
  /\ unresolved = Pairs

Inspect(h) ==
  LET remaining == {p \in unresolved : SameAt(p, h)}
      (* The deliberate fault ignores all outgoing links when the
         reading itself cannot distinguish another pair. *)
      follow == IF Prune /\ remaining = unresolved THEN {} ELSE Links(h)
  IN /\ inspected' = inspected \cup {h}
     /\ pending' = (pending \cup follow) \ inspected'
     /\ unresolved' = remaining

Probe == \E h \in pending : Inspect(h)
Done == pending = {}
Next == Probe \/ (Done /\ UNCHANGED vars)
UnfairSpec == Init /\ [][Next]_vars
Spec == UnfairSpec /\ WF_vars(Probe)

(* Independent expectations for this finite graph. No traversal step
   consults the list of reachable handles or the expected answer. *)
Reachable == IF Mode = "linked" THEN Base \cup {52} ELSE Base
ExpectedPairs ==
  IF Mode = "isolated" THEN {p \in Pairs : p[2] = p[1] + 8} ELSE {}

TypeOK ==
  /\ inspected \cup pending \subseteq Handles
  /\ inspected \cap pending = {}
  /\ unresolved \subseteq Pairs

Accounting ==
  unresolved = {p \in Pairs : \A h \in inspected : SameAt(p, h)}

FrontierExact ==
  pending = ({41} \cup UNION {Links(h) : h \in inspected}) \ inspected

ReachableCover == Done => inspected = Reachable
Distinctions == Done => unresolved = ExpectedPairs
AbsoluteCompleteness == Done => unresolved = {}
Terminates == <>[]Done
=========================================================================
