---------------------------- MODULE LawDiscovery ----------------------------
EXTENDS Integers, FiniteSets

(* Each trial resets a synthetic mechanical system with position x and
   previous position x-v. A trial reports the next position. The experiment
   may use any schedule that respects coordinatewise predecessors.
   Degree bounds the learner's search. Quartic switches the simulator.
   AxesOnly is an intentionally incomplete experiment design. *)

CONSTANTS Degree, Quartic, AxesOnly
ASSUME /\ Degree \in {3,4}
       /\ Quartic \in BOOLEAN
       /\ AxesOnly \in BOOLEAN

Triangle == {p \in (0..Degree) \X (0..Degree) : p[1]+p[2] <= Degree}
Training == {p \in Triangle : ~AxesOnly \/ p[1]=0 \/ p[2]=0}
HeldOut == ((0..5) \X (0..5)) \ Training
Below(p) == {q \in Training : q # p /\ q[1] <= p[1] /\ q[2] <= p[2]}

(* This rival term vanishes at all degree-three training sites. *)
Extra(x) == x * (x-1) * (x-2) * (x-3)
NextPosition(x,v) ==
    x + v - 2*x - 3*v - x*x*x - 2*x*x*v + (IF Quartic THEN Extra(x) ELSE 0)
Observed(p) == NextPosition(p[1],p[2]) - p[1] - p[2]

(* Binomial basis on nonnegative integers. All divisions are exact. *)
Bin(n,k) ==
    CASE k = 0 -> 1
      [] k = 1 -> n
      [] k = 2 -> (n*(n-1)) \div 2
      [] k = 3 -> (n*(n-1)*(n-2)) \div 6
      [] k = 4 -> (n*(n-1)*(n-2)*(n-3)) \div 24

RECURSIVE Total(_,_,_)
Total(c,p,terms) ==
    IF terms = {} THEN 0
    ELSE LET q == CHOOSE t \in terms : TRUE
         IN c[q] * Bin(p[1],q[1]) * Bin(p[2],q[2])
            + Total(c,p,terms \ {q})
Predict(c,p) == Total(c,p,Training)

VARIABLES sampled, coeff
vars == <<sampled, coeff>>
Init == /\ sampled = {}
        /\ coeff = [p \in Training |-> 0]

(* At p the new basis term is one. Every other term that could
   contribute has already been fitted. A zero residual is a measurement
   too, and does not justify skipping any later trial. *)
Trial(p) ==
    /\ p \in Training \ sampled
    /\ Below(p) \subseteq sampled
    /\ sampled' = sampled \cup {p}
    /\ coeff' = [coeff EXCEPT ![p] = Observed(p) - Predict(coeff,p)]

Collect == \E p \in Training \ sampled : Trial(p)
Done == sampled = Training
Next == Collect \/ (Done /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Collect)
Completes == <>[]Done

Accounting ==
    /\ sampled \subseteq Training
    /\ DOMAIN coeff = Training
    /\ \A p \in sampled : Below(p) \subseteq sampled
    /\ \A p \in Training \ sampled : coeff[p] = 0
Fit == \A p \in sampled : Predict(coeff,p) = Observed(p)
HeldOutFit == Done => \A p \in HeldOut : Predict(coeff,p) = Observed(p)

(* Independent expectations used only by the checks. *)
Expected(p) ==
    CASE p \in {<<1,0>>,<<0,1>>} -> -3
      [] p \in {<<2,0>>,<<3,0>>} -> -6
      [] p = <<1,1>> -> -2
      [] p = <<2,1>> -> -4
      [] p = <<4,0>> /\ Quartic -> 24
      [] OTHER -> 0
Recovered == \A p \in sampled : coeff[p] = Expected(p)
Alias ==
    (Degree=3 /\ Quartic) =>
        /\ \A p \in Training : Extra(p[1]) = 0
        /\ (Done => Observed(<<4,0>>) - Predict(coeff,<<4,0>>) = 24)
AxisGap ==
    (Done /\ AxesOnly) =>
        Observed(<<1,1>>) - Predict(coeff,<<1,1>>) = -2
=============================================================================
