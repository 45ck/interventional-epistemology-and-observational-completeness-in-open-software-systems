-------------------------- MODULE Justification --------------------------
EXTENDS Naturals, FiniteSets

(* A rule family r[i] lists alternative sufficient sets for claim i.
   {} lists no rule. {{}} lists one rule with no premises.
   A state s is a set of accepted claims. A fixed point is a state
   in which the exact support equations hold in both directions. *)
Table(r) ==
    [s \in SUBSET (DOMAIN r) |-> {i \in DOMAIN r : \E p \in r[i] : p \subseteq s}]
Monotone(f) == \A s,t \in DOMAIN f : s \subseteq t => f[s] \subseteq f[t]
Fixed(f) == {s \in DOMAIN f : f[s] = s}

(* Generate positive systems using minimal sufficient sets. Compare
   the result with a separate filter over all 256 pair truth tables. *)
Pair == 1..2
Antichains == {a \in SUBSET (SUBSET Pair) :
                  \A s,t \in a : s \subseteq t => s = t}
Pairs == {Table(r) : r \in [Pair -> Antichains]}
AllMaps == [(SUBSET Pair) -> (SUBSET Pair)]
Census ==
    /\ Cardinality(AllMaps) = 256
    /\ Cardinality(Antichains) = 6
    /\ Cardinality(Pairs) = 36
    /\ Pairs = {f \in AllMaps : Monotone(f)}
    /\ [n \in 1..4 |-> Cardinality({f \in Pairs : Cardinality(Fixed(f)) = n})]
         = <<12,17,6,1>>
    /\ Cardinality({f \in Pairs : f[{}] = {} /\ f[Pair] = Pair}) = 16

(* Labels 1,2,3,4 may stand for existence, distinction, logic and
   possibility. Their dependencies here are hypotheses to test.
   Seeded adds an unconditional rule for 1 to Ring. That makes the
   old 4-to-1 rule redundant. Joint then requires 4 as well as 1
   to infer 2. Split seeds only one of two separate cycles. *)
Roles == 1..4
Ring   == Table(<<{{4}},    {{1}},   {{2}}, {{3}}>>)
Seeded == Table(<<{{4},{}}, {{1}},   {{2}}, {{3}}>>)
Broken == Table(<<{},       {{1}},   {{2}}, {{3}}>>)
Joint  == Table(<<{{4},{}}, {{1,4}}, {{2}}, {{3}}>>)
Split  == Table(<<{{2},{}}, {{1}},   {{4}}, {{3}}>>)
Mixed  == Table(<<{{}},     {{1}},   {},    {{3}}>>)
Self   == Table(<<{{1}},    {{2}},   {{3}}, {{4}}>>)
Examples == {Ring, Seeded, Broken, Joint, Split, Mixed, Self}

(* A nonmonotone table has one fixed point {1}, but toggles claim 1
   whenever claim 2 is present. The upper estimate starts in this trap. *)
Flip == [s \in SUBSET Pair |-> CASE s = {1} -> {1}
                                  [] s = Pair -> {2}
                                  [] OTHER -> Pair]

CONSTANT Mode
ASSUME Mode \in {"examples","all","ring","joint","mixed","flip"}
ASSUME Census /\ Cardinality(Examples) = 7 /\ (\A g \in Examples : Monotone(g))
ASSUME ~Monotone(Flip) /\ Fixed(Flip) = {{1}}
Claims == IF Mode \in {"all","flip"} THEN Pair ELSE Roles
Inputs == CASE Mode = "all" -> Pairs
            [] Mode = "examples" -> Examples
            [] Mode = "ring" -> {Ring}
            [] Mode = "joint" -> {Joint}
            [] Mode = "mixed" -> {Mixed}
            [] OTHER -> {Flip}

VARIABLES system, low, high
vars == <<system, low, high>>
Init == /\ system \in Inputs /\ low = {} /\ high = Claims

(* Recompute one disagreeing bit on either side. Both directions
   use the same update. Monotone motion must follow from the input. *)
Update(s,i) == IF i \in system[s] THEN s \cup {i} ELSE s \ {i}
FromBelow(i) == /\ low # Update(low,i)
                /\ low' = Update(low,i)
                /\ UNCHANGED <<system, high>>
FromAbove(i) == /\ high # Update(high,i)
                /\ high' = Update(high,i)
                /\ UNCHANGED <<system, low>>
Done == low = system[low] /\ high = system[high]
Next == (\E i \in Claims : FromBelow(i) \/ FromAbove(i))
        \/ (Done /\ UNCHANGED vars)
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ (\A i \in Claims : WF_vars(FromBelow(i)) /\ WF_vars(FromAbove(i)))
Settles == <>[]Done

(* Compare the search to all solutions, without replaying the updates. *)
Typed == DOMAIN system = SUBSET Claims /\ low \subseteq Claims /\ high \subseteq Claims
Bounds == /\ low \subseteq system[low]
          /\ system[high] \subseteq high
          /\ Fixed(system) # {}
          /\ \A s \in Fixed(system) : low \subseteq s /\ s \subseteq high
Extremes == Done =>
    /\ low = {i \in Claims : \A s \in Fixed(system) : i \in s}
    /\ high = UNION Fixed(system)
    /\ (low = high) = (Cardinality(Fixed(system)) = 1)
    /\ (low = {}) = (system[{}] = {})
    /\ (high = Claims) = (system[Claims] = Claims)
Controls == Done /\ Claims = Roles =>
    /\ system = Ring   => Fixed(system) = {{},Roles}
    /\ system = Seeded => Fixed(system) = {Roles}
    /\ system = Broken => Fixed(system) = {{}}
    /\ system = Joint  => Fixed(system) = {{1},Roles}
    /\ system = Split  => Fixed(system) = {{1,2},Roles}
    /\ system = Mixed  => Fixed(system) = {{1,2}}
    /\ system = Self   => Fixed(system) = SUBSET Roles

(* Deliberately false conclusions, each checked separately. *)
CircularIsDerived == Done /\ high = Claims => low = Claims
OneSeedSuffices == Done /\ system[{}] = {1} /\ high = Claims => low = Claims
IntervalExact == Done => \A s \in SUBSET Claims :
    low \subseteq s /\ s \subseteq high => system[s] = s
==========================================================================
