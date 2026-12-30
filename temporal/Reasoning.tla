----------------------------- MODULE Reasoning -----------------------------
EXTENDS Naturals, FiniteSets

(* One observation, one later question, no other channel. The encoder
   keeps a message identifying a block of inputs. The decoder sees only
   the message. The cost is the number of distinct messages in use. *)
CONSTANT Mode
ASSUME Mode \in {"target", "all", "hidden", "first"}
Cases == 1..3
Answers == 0..2
Target == <<{0,1}, {1,2}, {0,2}>>
Tables == [Cases -> (SUBSET Answers) \ {{}}]
Panel == IF Mode = "hidden" THEN Cases \ {3} ELSE Cases

(* Group equal labels. Three labels suffice even for the identity
   encoder. Renaming a label cannot change the induced partition. *)
Blocks(f) == {{j \in Cases : f[j] = f[i]} : i \in Cases}
Designs == {Blocks(f) : f \in [Cases -> Cases]}
Encode(p,i) == CHOOSE b \in p : i \in b

VARIABLES allowed, tried, accepted
vars == <<allowed, tried, accepted>>
Init ==
    /\ allowed \in (IF Mode = "all" THEN Tables ELSE {Target})
    /\ tried = {}
    /\ accepted = {}

(* A trial asks for a single common answer over each observed block. *)
Choices(b) == {a \in Answers : \A i \in b \cap Panel : a \in allowed[i]}
Passes(p) == \A b \in p : Choices(b) # {}
Decoder(p) == [b \in p |-> CHOOSE a \in Choices(b) : TRUE]
Done == tried = Designs \/ (Mode = "first" /\ accepted # {})
Winners == {p \in accepted : \A q \in accepted : Cardinality(p) <= Cardinality(q)}
Inspect ==
    /\ ~Done
    /\ UNCHANGED allowed
    /\ \E p \in Designs \ tried :
        /\ tried' = tried \cup {p}
        /\ accepted' = IF Passes(p) THEN accepted \cup {p} ELSE accepted
Next == Inspect \/ (Done /\ UNCHANGED vars)
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ WF_vars(Inspect)
Completes == <>[]Done

(* Independent check. Enumerate all 27 answer functions directly. Each
   valid function can send its answer as the message. Any correct
   encoder and decoder together induce one such function, whose range
   cannot be larger than the number of messages. *)
Valid == {f \in [Cases -> Answers] : \A i \in Cases : f[i] \in allowed[i]}
Cost(f) == Cardinality({f[i] : i \in Cases})
Best == {f \in Valid : \A g \in Valid : Cost(f) <= Cost(g)}
Realizable(p) == \E f \in Valid : \A b \in p : Cardinality({f[i] : i \in b}) = 1

Accounting == accepted \subseteq tried /\ tried \subseteq Designs
ExactTrials == Done => accepted = {p \in Designs : Realizable(p)}
DecoderSound == Done =>
    \A p \in Winners, i \in Cases : Decoder(p)[Encode(p,i)] \in allowed[i]
Justified == Done =>
    /\ Winners # {}
    /\ \A p \in Winners, q \in Designs : Cardinality(q) <= Cardinality(p) => q \in tried
NoCheaper == Done => \A p \in Winners, f \in Valid : Cardinality(p) <= Cost(f)
AllOptima == Done => Winners = {Blocks(f) : f \in Best}

(* The target has three optimal partitions and six optimal answer
   functions. One witness retains {1,2} or {3}, then replies 1 or 0. *)
Census == tried = {} =>
    /\ Cardinality(Designs) = 5
    /\ Cardinality(Tables) = 343
    /\ allowed = Target =>
        /\ Cardinality(Valid) = 8
        /\ Cardinality(Best) = 6
        /\ <<1,1,0>> \in Best
        /\ \A f \in Best : Cost(f) = 2
TargetResult == Done /\ allowed = Target =>
    /\ Cardinality(Winners) = 3
    /\ {{1,2},{3}} \in Winners
    /\ \A p \in Winners : Cardinality(p) = 2

(* False control. Each pair can agree on a different answer. *)
PairwiseEnough ==
    \A p \in tried :
        (\A b \in p : \A i,j \in b : allowed[i] \cap allowed[j] # {}) => p \in accepted
=============================================================================
