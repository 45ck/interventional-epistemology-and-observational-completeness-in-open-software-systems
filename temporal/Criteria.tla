------------------------------ MODULE Criteria ------------------------------
EXTENDS Naturals, FiniteSets

(* Higher ranks win. Consecutive ranks starting at 1 give one encoding
   per weak order. Check the encoding against all total transitive
   relations on three alternatives, including the all-tied case. *)
Items == 1..3
Menus == (SUBSET Items) \ {{}}
Pairs == {m \in Menus : Cardinality(m) = 2}
Levels(r) == {r[i] : i \in Items}
Orders == {r \in [Items -> Items] : Levels(r) = 1..Cardinality(Levels(r))}
Relation(r) == {p \in Items \X Items : r[p[1]] >= r[p[2]]}
Weak(g) ==
    /\ \A i,j \in Items : <<i,j>> \in g \/ <<j,i>> \in g
    /\ \A i,j,k \in Items : <<i,j>> \in g /\ <<j,k>> \in g => <<i,k>> \in g
Top(r,m) == {i \in m : \A j \in m : r[i] >= r[j]}
Mirror(r) == [i \in Items |-> 1 + Cardinality(Levels(r)) - r[i]]
Worlds == Orders \X Orders

(* A fixed menu collection identifies every order iff its full response
   tables separate the orders. Also test a lossy copy of the table that
   records only the smallest numbered winner on each menu. *)
Tables(a) == {[m \in a |-> Top(r,m)] : r \in Orders}
Separating == {a \in SUBSET Menus : Cardinality(Tables(a)) = Cardinality(Orders)}
First(s) == CHOOSE i \in s : \A j \in s : i <= j
Reduced(t) == [m \in DOMAIN t |-> First(t[m])]
Census ==
    /\ Cardinality(Pairs) = 3 /\ Cardinality(Menus) = 7
    /\ Cardinality(Orders) = 13 /\ Cardinality(Worlds) = 169
    /\ {Relation(r) : r \in Orders} = {g \in SUBSET (Items \X Items) : Weak(g)}
    /\ \A r \in Orders : Mirror(r) \in Orders /\ Mirror(Mirror(r)) = r
    /\ Cardinality(Separating) = 16
    /\ Separating = {a \in SUBSET Menus : Pairs \subseteq a}
    /\ Cardinality({Reduced(t) : t \in Tables(Menus)}) = 6

CONSTANT Mode
ASSUME Mode \in {"pairs","all","missing","strict"}
ASSUME Census
Agenda == CASE Mode = "pairs" -> Pairs
            [] Mode = "missing" -> Menus \ {{2,3}}
            [] OTHER -> Menus
Inputs == IF Mode \in {"strict","missing"} THEN {<<3,2,1>>} ELSE Orders

(* Each possible world contains a behavioral ranking and a normative
   standard. Only the former generates responses. The investigator sees
   all tied winners. The empty answer marks a menu still to be asked. *)
VARIABLES hidden, answer, possible
vars == <<hidden, answer, possible>>
Init ==
    /\ hidden \in Inputs
    /\ answer = [m \in Agenda |-> {}]
    /\ possible = Worlds
Seen == {m \in Agenda : answer[m] # {}}
Done == Seen = Agenda
Ask ==
    /\ UNCHANGED hidden
    /\ \E m \in Agenda \ Seen :
        LET a == Top(hidden,m)
        IN /\ answer' = [answer EXCEPT ![m] = a]
           /\ possible' = {w \in possible : Top(w[1],m) = a}
Next == Ask \/ (Done /\ UNCHANGED vars)
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ WF_vars(Ask)
Completes == <>[]Done

(* Check the entire surviving product after each answer. A direct test
   requires tied winners and strict superiority over every nonwinner. *)
Fits(r) ==
    \A m \in Seen : \A i \in answer[m] : \A j \in m :
        IF j \in answer[m] THEN r[i] = r[j] ELSE r[i] > r[j]
Behaviors == {w[1] : w \in possible}
Standards == {w[2] : w \in possible}
Exact ==
    /\ hidden \in Inputs /\ DOMAIN answer = Agenda
    /\ \A m \in Agenda : answer[m] \subseteq m
    /\ Fits(hidden)
    /\ possible = {r \in Orders : Fits(r)} \X Orders
    /\ Standards = Orders
Readback == {p \in Items \X Items :
    IF p[1] = p[2] THEN TRUE ELSE p[1] \in answer[{p[1],p[2]}]}
Recovery == Pairs \subseteq Seen =>
    /\ Behaviors = {hidden}
    /\ Readback = Relation(hidden)

(* Two optional hypotheses about the response to a standard. A strict
   independent comparison i above j can resolve the direction when it
   distinguishes the two. Without either hypothesis it leaves five
   standards even after every menu has been asked. *)
Same == {w[2] : w \in {v \in possible : v[1] = v[2]}}
Opposite == {w[2] : w \in {v \in possible : v[1] = Mirror(v[2])}}
Either == Same \cup Opposite
Above(pool,i,j) == {s \in pool : s[i] > s[j]}
Links == Pairs \subseteq Seen =>
    /\ Same = {hidden} /\ Opposite = {Mirror(hidden)}
    /\ Cardinality(Either) = (IF hidden = <<1,1,1>> THEN 1 ELSE 2)
    /\ \A i,j \in Items : i # j =>
        /\ Cardinality(Above(Standards,i,j)) = 5
        /\ Above(Either,i,j) = CASE hidden[i] > hidden[j] -> {hidden}
                                  [] hidden[i] < hidden[j] -> {Mirror(hidden)}
                                  [] OTHER -> {}
Missing == Mode = "missing" /\ Done =>
    Behaviors = {<<3,2,1>>, <<3,1,2>>, <<2,1,1>>}

(* Deliberate overclaims, tested separately. *)
EnoughMenus == Done => Behaviors = {hidden}
ChoiceDeterminesStandard == Done => Cardinality(Standards) = 1
DirectionDetermined == Done => Cardinality(Either) = 1
OneWinnerEnough == Done =>
    {r \in Orders : Reduced([m \in Agenda |-> Top(r,m)]) = Reduced(answer)} = {hidden}
=============================================================================
