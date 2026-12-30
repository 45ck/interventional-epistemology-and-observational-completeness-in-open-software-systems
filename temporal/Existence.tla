------------------------------ MODULE Existence ------------------------------
EXTENDS Naturals, FiniteSets

(* Two unary predicates give four exact truth profiles, encoded by
   2*P + Q. A support contains one representative of each profile
   realised. The singleton {0} has an object. The support {} has none.
   These theories cannot count duplicates or distinguish equal profiles. *)
Profiles == 0..3
Supports == SUBSET Profiles
Theories == Supports \X Supports
Open == <<Profiles, {}>>
ZeroOrOneProfile == <<{0}, {}>>
EmptyOnly == <<{}, {}>>
CONSTANT Mode
ASSUME Mode \in {"target", "all", "orders", "empty", "mixed", "skip"}
Inputs == CASE Mode \in {"all", "orders"} -> Theories
            [] Mode = "empty" -> {EmptyOnly}
            [] Mode \in {"mixed", "skip"} -> {ZeroOrOneProfile}
            [] OTHER -> {Open}

(* An allowed-profile condition is universal over the objects.
   Every required profile has its own existential obligation. *)
Satisfies(t,s) ==
    /\ \A x \in s : x \in t[1]
    /\ \A b \in t[2] : \E x \in s : x = b

(* Independent enumeration by extending the least support. *)
Consistent(t) == t[2] \subseteq t[1]
Expected(t) == IF Consistent(t)
               THEN {t[2] \cup extra : extra \in SUBSET (t[1] \ t[2])}
               ELSE {}

VARIABLES theory, tried, accepted
vars == <<theory, tried, accepted>>
Init == /\ theory \in Inputs /\ tried = {} /\ accepted = {}
Pending == Supports \ tried
Done == Pending = {}

(* Check the population once from the open theory's initial state.
   Count direct trials here. ExactTrials checks the closed form below. *)
Census == tried = {} /\ theory = Open =>
    LET models == [t \in Theories |-> {s \in Supports : Satisfies(t,s)}]
        atLeast(t,k) == \A s \in models[t] : Cardinality(s) >= k
        minimum(t,k) == atLeast(t,k) /\ ~atLeast(t,k+1)
    IN /\ Cardinality(Supports) = 16
       /\ Cardinality(Theories) = 256
       /\ {t \in Theories : models[t] = {{}}} = {EmptyOnly}
       /\ Cardinality({t \in Theories : {} \in models[t] /\ models[t] # {{}}}) = 15
       /\ Cardinality({t \in Theories : models[t] # {} /\ {} \notin models[t]}) = 65
       /\ Cardinality({t \in Theories : models[t] = {}}) = 175
       /\ [i \in 1..5 |-> Cardinality({t \in Theories : minimum(t,i-1)})]
          = <<16, 32, 24, 8, 1>>

(* The target permits every inspection order. The bulk sweep uses a
   fixed order per theory. In "orders", try one pending representative
   of each outcome. Permuting two rejected supports or two accepted
   supports of equal size changes no count, minimum or existence answer.
   All supports, including others in the same class, must still be tried. *)
Outcome(s) == IF Satisfies(theory,s) THEN Cardinality(s) ELSE Cardinality(Profiles)+1
Options ==
    CASE Mode = "target" -> Pending
      [] Mode = "orders" ->
           {CHOOSE s \in Pending : Outcome(s) = k
            : k \in {Outcome(u) : u \in Pending}}
      [] OTHER -> {CHOOSE s \in Pending : TRUE}
Inspect ==
    /\ ~Done
    /\ UNCHANGED theory
    /\ \E s \in Options :
         /\ tried' = tried \cup {s}
         /\ accepted' = IF Satisfies(theory,s) /\ ~(Mode = "skip" /\ s = {})
                        THEN accepted \cup {s} ELSE accepted
Next == Inspect \/ (Done /\ UNCHANGED vars)
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ WF_vars(Inspect)
Completes == <>[]Done

(* The empty set of minima means no model. The singleton {0} as a
   set of sizes means that an empty model actually passed. *)
Sizes == {Cardinality(s) : s \in accepted}
Minima == {m \in Sizes : \A k \in Sizes : m <= k}
HasEmpty == {} \in accepted
HasObject == \E s \in accepted : s # {}
Accounting == accepted \subseteq tried /\ tried \subseteq Supports
ExactTrials == Done => accepted = Expected(theory)
Bounds == Done =>
    LET A == theory[1]
        B == theory[2]
        ok == B \subseteq A
    IN /\ (accepted # {}) = ok
       /\ HasEmpty = (B = {})
       /\ HasObject = (ok /\ A # {})
       /\ (HasObject /\ ~HasEmpty) = (ok /\ B # {})
       /\ Cardinality(accepted) = IF ok THEN 2^Cardinality(A \ B) ELSE 0
       /\ Sizes = IF ok THEN Cardinality(B)..Cardinality(A) ELSE {}
       /\ Minima = IF ok THEN {Cardinality(B)} ELSE {}
Controls == Done =>
    /\ theory = ZeroOrOneProfile => accepted = {{}, {0}} /\ Minima = {0}
    /\ theory = EmptyOnly => HasEmpty /\ ~HasObject
    /\ theory = <<{}, {0}>> => accepted = {} /\ Minima = {}
    /\ theory = <<{0}, {0}>> => ~HasEmpty /\ HasObject /\ Minima = {1}

(* False claims. Necessity here requires a model and rules out emptiness. *)
ConsistentImpliesInhabited == Done /\ accepted # {} => HasObject
PossibleImpliesNecessary == Done /\ HasObject => ~HasEmpty
=============================================================================
