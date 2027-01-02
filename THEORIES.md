## Theories and assumptions

Every theory (T) and assumption (A) this repository advances or relies on. Lean and TLA+ files are present but were not compiled or model-checked when this list was written.

### T-01: Exact decodability of a yes/no or finite-valued question from observations requires that cases with identical observations always have identical answers, and this condition is sufficient
- **Claim:** A question about a case is decodable from the available readings exactly when no two cases with the same readings have different answers.
- **Scope:** Any stipulated set of cases with fixed readings. The decoder may be noncomputable. The Lean statement `decodes_iff` is for yes/no goals. It says nothing about cases outside the stipulated set or about whether the question is the right one.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** Two cases with identical readings and different answers together with a function of the readings that answers both correctly, or a question with no such pair and no decoder.
- **Depends on:** A-01
- **Source:** `proofs/Boundary.lean`, `docs/method.ttl`; Z. Pawlak, Rough sets, International Journal of Computer and Information Sciences, 1982 (indiscernibility).
- **Origin:** established science

### T-02: Adaptive choice of probes cannot recover an answer that differs between two cases which agree on every accessible probe, so coverage of one domain gives no certificate for an unrestricted larger domain
- **Claim:** No order or adaptive policy of readings recovers a fact that no accessible reading depends on, and any nonempty set of cases can be extended with such a fact.
- **Scope:** Deterministic adaptive decision trees over stable readings with fixed access. A new source, a new intervention or a justified restriction on possible cases changes the result. A fixed random seed is covered, probability guarantees are not.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** An adaptive policy over the accessible probes that returns the right answer in both of two cases whose readings agree on all of them.
- **Depends on:** T-01
- **Source:** `proofs/Boundary.lean`, `proofs/TrustBoundary.lean`, `proofs/FoundationLimits.lean`, `docs/method.ttl`.
- **Origin:** agent-written

### T-03: Following every reference returned by a seed instrument discovers exactly the instruments reachable from that seed once no reference is pending, if each report is complete and has no false references
- **Claim:** An empty list of pending references is equivalent to having visited the whole reachable component.
- **Scope:** A reference graph that stays fixed during the run, with faithful reports. An omitted link defeats it. It gives no scheduling or response-time guarantee.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A run with complete faithful reports that ends with no pending reference while a reachable instrument was never visited.
- **Depends on:** A-02
- **Source:** `proofs/Boundary.lean`, `docs/method.ttl`, `temporal/Frontier.tla`.
- **Origin:** established science (graph search closure)

### T-04: Deleting anonymous measurement coordinates one at a time while every tied pair of cases stays separated yields a set from which no single coordinate can be removed, but not necessarily the smallest such set
- **Claim:** One deletion pass over aligned bit readings gives an inclusion-minimal set that preserves every distinction of the full set.
- **Scope:** Finite aligned frames on a fixed case set, conditional on the retained prior readings. Deletion order can change the size. No claim about new cases.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A pass whose result loses a distinction of the full set or still allows one coordinate to be deleted.
- **Depends on:** T-01
- **Source:** `proofs/Frames.lean`, `proofs/Expansion.lean`, `docs/method.ttl`.
- **Origin:** agent-written

### T-05: An experiment that branches on intermediate meter readings, or that gains one added coupling operation, can measure hidden device bits that no fixed sequence of the original operations can measure
- **Claim:** In the four-bit reversible device, feedback or an added actuator makes the product of two hidden bits measurable although no fixed word of the original operations can.
- **Scope:** The modelled device with one passive meter, deterministic reversible primitives, isolation and a correct transition model. Not a claim about physical instruments.
- **Evidence:** proved-under-premises Lean proof files present, not re-run here.
- **Refuted by:** A fixed word of the original operations that writes the product of the two hidden bits to the meter.
- **Depends on:** A-03
- **Source:** `proofs/Synthesis.lean`, `proofs/Feedback.lean`, `docs/invention.ttl`.
- **Origin:** agent-written

### T-06: Point measurements on a triangular integer grid with (d+1)(d+2)/2 sites are necessary and sufficient to identify a two-input integer response law whose difference order is known to be at most d (ten sites for order three)
- **Claim:** With a known order bound a finite set of exact readings fixes the law on the whole integer lattice, and for order three fewer than ten readings cannot.
- **Scope:** Exact unbounded integer readings, deterministic response, order bound holding on the unseen lattice. Noise and coefficient bounds are outside it. The ten-reading lower bound is the stated cubic case.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** Two laws of order at most three that agree on the ten sites and differ elsewhere, or a nine-query policy that identifies every such law.
- **Depends on:** A-03, A-04
- **Source:** `proofs/Laws.lean`, `docs/laws.ttl`; multivariate Newton interpolation on a simplex lattice.
- **Origin:** established science

### T-07: No finite set of point readings can certify a single polynomial response law when the degree is unrestricted, because a different polynomial matches every reading taken
- **Claim:** For every terminating deterministic query policy and polynomial there is another polynomial with the same transcript.
- **Scope:** Integer point queries and unrestricted degree. A justified degree bound or other closure argument removes the obstruction. No probability bound for randomised strategies.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A terminating query policy that gives different transcripts for every pair of different polynomials.
- **Depends on:** T-02
- **Source:** `proofs/LawLimits.lean`, `docs/laws.ttl`; underdetermination of curve fitting by finite data (N. Goodman, Fact, Fiction, and Forecast, 1955).
- **Origin:** established science

### T-08: An inverse pressure-volume relation with an intercept fitted to the first 13 rows of Boyle's 1662 air table predicts the remaining 12 rows far better than a straight line
- **Claim:** The held-out root mean squared error is 0.6604 for the inverse form and 24.5593 for the straight line.
- **Scope:** One historical table, checked after the law was already known, with three inconsistent printed totals. It does not establish the scope of the physical law.
- **Evidence:** published-data Recorded retrospective fit on a published historical table, not re-run here.
- **Refuted by:** Rerunning the fit on the same rows and getting a straight line that predicts the 12 held-out rows as well or better.
- **Depends on:** none
- **Source:** `observations/boyle.json`, `docs/law-experiments.ttl`, `README.ttl`; R. Boyle, 1662, transcription at https://web.lemoyne.edu/giunta/classicalcs/boyleform.html.
- **Origin:** established science

### T-09: Grouping action histories by identical readings after every continuation gives the smallest state representation that predicts all future experiments of a resettable deterministic system, up to renaming
- **Claim:** Histories that any future test separates must be kept apart, and no other distinction is needed.
- **Scope:** Resettable repeatable systems with a given action alphabet and observable. Differences that never change a reading stay merged.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** An exact predictor that merges two histories which a future test separates.
- **Depends on:** A-03
- **Source:** `proofs/ActionAlgebra.lean`, `docs/representations.ttl`; A. Nerode, Linear automaton transformations, Proceedings of the AMS, 1958.
- **Origin:** established science

### T-10: A known upper bound N on the number of states lets a finite set of reset experiments replace all continuations: two deterministic machines with at most N and M states that agree up to length N+M-2 agree forever
- **Claim:** A state-count bound turns agreement on bounded tests into agreement on every input length.
- **Scope:** Finite deterministic machines with reliable reset and a valid state bound. Without the bound the conclusion fails. It does not give the minimum number of adaptive queries.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** Two machines within the bounds that agree up to that length and differ on a longer word.
- **Depends on:** A-03
- **Source:** `proofs/StateDiscovery.lean`, `docs/representations.ttl`; E. F. Moore, Gedanken-experiments on sequential machines, 1956.
- **Origin:** established science

### T-11: Observed predictions can fix the predictive states of a controlled system while leaving its binary coordinates and its primitive operations non-unique
- **Claim:** The same data admit several coordinate pairs or several smallest generating sets, so choosing one needs an extra constraint.
- **Scope:** The finite triangle and two-switch examples and the stated coordinate class. A different cost on operations or a locality rule can pick one.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A proof that only one coordinate assignment or generating pair in the stated class fits the readings with no added constraint.
- **Depends on:** T-09
- **Source:** `proofs/Coordinates.lean`, `docs/representations.ttl`.
- **Origin:** agent-written

### T-12: A complete list of premise-free theorems does not identify the inference rules of a logic, because classical logic and the Logic of Paradox agree on all negation and disjunction theorems yet differ on what premises entail
- **Claim:** Logics must be compared on consequences from premises, not on theorems alone.
- **Scope:** Formulas built from variables, negation and disjunction with the stated two and three valued semantics.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A theorem of that language holding in one of the two logics and not the other, or no premise set that separates them.
- **Depends on:** none
- **Source:** `proofs/MatrixLogic.lean`, `docs/foundations.ttl`; G. Priest, The logic of paradox, Journal of Philosophical Logic, 1979.
- **Origin:** established science

### T-13: Complete knowledge of every consequence of a logic does not determine which minimal set of rules generated it
- **Claim:** Different smallest rule bases, even with no rule in common, can produce exactly the same consequences.
- **Scope:** The stated rule grammar, shown on a three-sentence example. A fixed preference or extra provenance can choose a basis.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A proof that the two example rule cycles derive different consequences or that one smallest basis must be shared.
- **Depends on:** none
- **Source:** `proofs/Consequence.lean`, `proofs/FoundationLimits.lean`, `docs/foundations.ttl`.
- **Origin:** established science (non-uniqueness of axiomatisations; D. Maier, The Theory of Relational Databases, 1983, minimal covers)

### T-14: Under a monotone justification property, the sufficient assumption sets are uniquely determined by tests only when every minimal success and every maximal failure has been observed
- **Claim:** Removing assumptions one at a time can miss alternative supports, and any unobserved boundary set leaves two rival answers.
- **Scope:** A finite exhaustive inventory of assumptions and monotone success. Defaults, resource limits or conflicts break monotonicity. Says nothing about assumptions outside the inventory.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A consistent test record missing a boundary set that still admits only one monotone property.
- **Depends on:** A-02
- **Source:** `proofs/AssumptionSupport.lean`, `metatheory.blood`, `docs/metatheory.ttl`; D. Gunopulos and coauthors, Discovering all most specific sentences, ACM TODS 2003.
- **Origin:** established science

### T-15: Requiring a matching source countermodel for every rejected target conclusion, uniformly over all semantics, is equivalent over constructive reasoning to double negation elimination
- **Claim:** The matching principle cannot be proved without that classical rule, and that rule suffices.
- **Scope:** The Lean encoding of semantics in this study. Individual decidable cases hold constructively.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A constructive Lean proof of the uniform principle that takes no double negation premise.
- **Depends on:** none
- **Source:** `proofs/Transfer.lean`, `docs/metatheory.ttl`.
- **Origin:** agent-written

### T-16: The minimum number of stored states for answering a question about n bits rises from 2 to 2^n when the question arrives after the bits are compressed instead of before
- **Claim:** The order of access alone changes the memory an exact reasoner needs.
- **Scope:** Deterministic total exact answering of one of n bit questions. Noise, error budgets, randomness and external storage need other models.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** An encoder with fewer than 2^n records that answers every late bit question exactly.
- **Depends on:** 45ck/ambiguity-lab#T-01
- **Source:** `proofs/ReasoningCapacity.lean`, `docs/reasoning.ttl`; I. Kremer, N. Nisan and D. Ron, On randomized one-round communication complexity, 1999 (index problem).
- **Origin:** established science

### T-17: An exact evidence-based list of the prerequisites of each situation exists if and only if every needed prerequisite is expressible and situations with the same evidence need the same prerequisites
- **Claim:** Both conditions are necessary and together sufficient for an inventory with no omissions and no spurious entries.
- **Scope:** Relative to an outside model of situations, requirements and meanings. The general theorem gives no algorithm for building that model.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** An exact inventory where two situations share evidence but need different prerequisites, or a need with no expression.
- **Depends on:** T-01
- **Source:** `proofs/ReasoningConditions.lean`, `docs/reasoning.ttl`.
- **Origin:** agent-written

### T-18: Among sentences of the form for all x there is y over one binary relation, any that has a nonempty model has one with at most four objects, and some require exactly four
- **Claim:** The smallest world forced by such a rule has one to four objects, and four is reached.
- **Scope:** One binary relation, Boolean values, no names, equality or other predicates.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A rule of that form whose smallest model has five or more objects, or none that needs four.
- **Depends on:** none
- **Source:** `proofs/DistinctionLaws.lean`, `docs/distinction.ttl`.
- **Origin:** agent-written

### T-19: Premises that a one-object world satisfies cannot force a second object, and positive formulas over freely interpreted relations are all satisfied there
- **Claim:** Without negation, falsity or fixed interpretations no theory in that language can require two distinct things.
- **Scope:** One-sorted languages built from equations, relation atoms, truth, and, or, implication and both quantifiers with freely chosen relations.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A theory in that language that is false in the one-object model with all relations true.
- **Depends on:** none
- **Source:** `proofs/DistinctionModels.lean`, `docs/distinction.ttl`.
- **Origin:** established science (the trivial structure models every positive theory, see W. Hodges, Model Theory, 1993)

### T-20: No conclusion follows from the empty premise set in every consequence relation satisfying reflexivity, weakening, cut and substitution, so the existence of anything cannot be derived from structural rules alone
- **Claim:** The relation that licenses only the premises satisfies all four rules and derives nothing from nothing.
- **Scope:** The class of all structural consequence relations over a type of expressions. A calculus with fixed connectives or axioms may prove more.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A conclusion that every such relation derives from no premises.
- **Depends on:** none
- **Source:** `proofs/ExistenceRules.lean`, `docs/existence.ttl`; J. Los and R. Suszko, Remarks on sentential logics, 1958 (structural consequence).
- **Origin:** established science

### T-21: A monotone rule system that derives a statement of its own reliability from premises true in a situation also admits a denial of that reliability there, so its positive self-endorsement cannot be the unique verdict
- **Claim:** Deriving one's own reliability rules out a unique positive answer about it.
- **Scope:** Monotone operators on sets of claims with reliability meaning that every licensed conclusion is true in that situation, two-valued truth.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A monotone system that derives its reliability from true premises and has only the positive verdict.
- **Depends on:** none
- **Source:** `proofs/JustificationReflection.lean`, `docs/justification.ttl`; related to M. H. Loeb, 1955, and A. Tarski, 1936.
- **Origin:** agent-written

### T-22: If the correct standard of justification can vary independently of everything observed, then no record of choices, however complete or from however many observers, identifies that standard
- **Claim:** Behaviour alone cannot tell which standard is right without an assumption linking the standard to behaviour.
- **Scope:** Arbitrary observation and answer types where every standard stays compatible with every record. A justified bridge assumption or new constraining evidence changes it.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A record that rules out a standard under the stated independence premise.
- **Depends on:** T-01
- **Source:** `proofs/CriteriaIndependence.lean`, `docs/criteria.ttl`.
- **Origin:** agent-written

### T-23: A complete record of choices over menus is explained by one ranking with ties exactly when it satisfies contraction and expansion consistency, which says nothing about whether that ranking is justified
- **Claim:** Conditions alpha and beta characterise choice behaviour that one weak order explains.
- **Scope:** Finite items and nonempty choices on every menu. Partial records need a search over completions.
- **Evidence:** proved-under-premises Lean proof file present, not re-run here.
- **Refuted by:** A choice record satisfying both conditions that no ranking with ties produces, or the reverse.
- **Depends on:** none
- **Source:** `proofs/CriteriaChoice.lean`, `docs/criteria.ttl`; A. Sen, Choice functions and revealed preference, Review of Economic Studies, 1971.
- **Origin:** established science

### T-24: Zero detected misses in n independent audits of an unchanged population bounds the detectable miss rate below 1 - 0.05^(1/n) with one-sided 95 percent confidence
- **Claim:** At n = 299 the bound is just under 1 percent per trial.
- **Scope:** Frozen procedure, independent draws, unchanged population and an accurate independent audit. A miss the audit cannot see is not bounded. No production trials were collected.
- **Evidence:** untested Worked calculation in the scope file, no proof file and no data.
- **Refuted by:** A correct derivation under these premises that gives a larger upper limit.
- **Depends on:** A-05
- **Source:** `docs/scope.ttl`; J. Hanley and A. Lippman-Hand, If nothing goes wrong, is everything all right, JAMA 1983.
- **Origin:** established science

### T-25: A timely observation of the final seat allocation, independent of the application record, separates a correct booking confirmation from a false one that the confirmation-time reports cannot separate
- **Claim:** A local reservation simulation can produce identical visible reports with different outcomes, and a new timely reading can separate them without breaking a clean booking.
- **Scope:** Proposed local simulation only. No live system.
- **Evidence:** untested The study is marked proposed and has open issues.
- **Refuted by:** A false and a true confirmation that stay identical under every timely independent reading, or a reading that separates them but breaks the clean control.
- **Depends on:** T-01
- **Source:** `README.ttl`, `docs/scope.ttl`.
- **Origin:** agent-written

### A-01: The set of cases is stipulated in advance and each case gives stable readings that are aligned to the right case
- **Claim:** Cases, readings and their pairing are taken as given.
- **Scope:** All finite panel studies. A changing service needs time-indexed cases and scheduler choices.
- **Evidence:** untested Taken as given by the study.
- **Refuted by:** Repeating a case and getting a different reading, or a reading attached to the wrong case.
- **Depends on:** none
- **Source:** `docs/method.ttl`, `docs/scope.ttl`.
- **Origin:** agent-written

### A-02: Instrument reports and recorded trial results are complete and faithful about what they report
- **Claim:** Supplied references, readings and trial answers are neither missing nor false.
- **Scope:** Discovery by references, assumption search and supplied frames. Adversarial reporting is outside the model.
- **Evidence:** untested Taken as given by the study.
- **Refuted by:** An omitted reference or a false answer found by an independent check.
- **Depends on:** none
- **Source:** `docs/method.ttl`, `docs/metatheory.ttl`, `proofs/Boundary.lean`.
- **Origin:** agent-written

### A-03: The experimenter has a reliable reset, repeatable deterministic responses and a correct model of the allowed actions on an isolated system
- **Claim:** Experiments can be repeated and their primitive effects are known or stable.
- **Scope:** Synthesis, representation and law studies. Noise, drift and coupling to the environment are outside.
- **Evidence:** untested Taken as given by the study.
- **Refuted by:** The same action sequence from reset giving different readings.
- **Depends on:** none
- **Source:** `docs/invention.ttl`, `docs/representations.ttl`.
- **Origin:** agent-written

### A-04: The simulated motion law depends only on the last two positions at unit time steps with exact integer readings
- **Claim:** A second difference and one extra lag capture the state.
- **Scope:** The law discovery study only.
- **Evidence:** untested Taken as given by the study.
- **Refuted by:** Two identical preparations of the last two positions giving different next positions.
- **Depends on:** A-03
- **Source:** `docs/laws.ttl`.
- **Origin:** agent-written

### A-05: The question asked and the intended correct answers are supplied from outside and are justified separately from the proofs
- **Claim:** The method can test whether readings determine an answer, not whether the question or answer key is right.
- **Scope:** Every study that uses a target or goal.
- **Evidence:** untested Stated as a separate task in the abstract.
- **Refuted by:** A way to derive the right question and answers from the readings alone under no added premise.
- **Depends on:** none
- **Source:** `README.ttl`, `docs/reasoning.ttl`.
- **Origin:** agent-written

### A-06: The Lean checker, the surrounding metatheory and the Blood runtime are trusted, and the Blood programs are assumed to match the formal statements where no proof links them
- **Claim:** Executable results are not proved to implement the Lean specifications.
- **Scope:** All computed counts and search outputs.
- **Evidence:** untested The study states that no proof links the executable to every specification.
- **Refuted by:** A disagreement between program output and the Lean statement on the same input.
- **Depends on:** none
- **Source:** `README.ttl`, `docs/metatheory.ttl`.
- **Origin:** agent-written

### A-07: The temporal models assume a fair scheduler so that enabled investigation steps are eventually taken
- **Claim:** The eventual-completion properties hold only when fairness holds.
- **Scope:** The TLA+ studies and their finite configurations.
- **Evidence:** tested The repo records TLC runs with deliberate unfair variants failing, model only, not re-run here.
- **Refuted by:** An eventual-completion property that still holds for all configurations with fairness removed.
- **Depends on:** none
- **Source:** `README.ttl`, `temporal/Frontier.tla`, `temporal/Criteria.tla`.
- **Origin:** agent-written
