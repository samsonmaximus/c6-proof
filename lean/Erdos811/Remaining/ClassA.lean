/-
The target with class (a) reduced to the 51 named supports of lane L-QR (lane L-LEAN-MERGE).

`Cert.ClassA.classAExcluded_of_QR` (lane L-LEAN-STD, `Erdos811/Cert/ClassA/Final.lean`) proves
`ClassAExcluded (Gstar avgBase)` from `hQR` and a hypothesis `hcomp`, which is the statement of
`QA.classA_complete` (lane L-LEAN-QA, merged here from `lean_qa/`).  Supplying `classA_complete` for
`hcomp` (checked by Lean: the lists `cubesA`, `listedA`, `nfRecords`, `namedQD`, `namedQR` are the same
constants) leaves the class (b) cubes and `hQR`.

Not imported by `Erdos811.lean`: the modules of `Erdos811/Cert/ClassA/` are outside the default target.
-/
import Erdos811.Remaining.Main
import Erdos811.QA.Complete
import Erdos811.Cert.ClassA.Final

namespace Erdos811

/-- The target statement from the class (b) cube records and the 51 named supports of lane L-QR. -/
theorem erdos811_C6_of_cubes_QR (hcub : Census.ClassBCubesExcluded)
    (hQR : ∀ S ∈ QA.namedQR, Census.Excluded (Census.suppTables S)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  erdos811_C6_of_remaining hcub (Cert.ClassA.classAExcluded_of_QR hQR QA.classA_complete)

example (hcub : Census.ClassBCubesExcluded)
    (hQR : ∀ S ∈ QA.namedQR, Census.Excluded (Census.suppTables S)) :
    type_of% @erdos811_C6 := erdos811_C6_of_cubes_QR hcub hQR

end Erdos811

#print axioms Erdos811.erdos811_C6_of_cubes_QR
