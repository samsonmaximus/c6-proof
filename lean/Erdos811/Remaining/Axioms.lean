/-
`#print axioms` (printed during the build) for the theorems merged by lane L-LEAN-MERGE: P′ (`lean_p/`),
the completeness of class (a) (`lean_qa/`), and the consolidated top theorem.  The full axiom audits of
the two merged parts are `Erdos811/Pprime/Axioms.lean` and `Erdos811/QA/Axioms.lean`.
-/
import Erdos811.Remaining.Main
import Erdos811.QA.Complete

#print axioms Erdos811.pprime
#print axioms Erdos811.QA.classA_complete
#print axioms Erdos811.erdos811_C6_of_remaining
