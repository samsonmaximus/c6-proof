/-
The target from the two propositions that remain (lane L-LEAN-MERGE, 29 Nov 2026).

`Census.erdos811_C6_of_parts` (`Erdos811/Census/Assembly.lean`) takes four hypotheses: `Pprime`,
`ClassBCubesExcluded`, `ClassBSinglesExcluded (Gstar avgBase)` and `ClassAExcluded (Gstar avgBase)`.
Two of them are now theorems:

* `Erdos811.pprime : Pprime` (lane L-LEAN-P, merged from `lean_p/`: `Erdos811/Pprime/Main.lean`);
* `Cert.CoverSingles.classBSinglesExcluded : ClassBSinglesExcluded (Gstar avgBase)` (lanes L-LEAN-RD,
  L-LEAN-COV: `Erdos811/Cert/CoverSingles/All.lean`).

So `erdos811_C6_of_remaining` leaves `ClassBCubesExcluded` (the cube batches, `Erdos811/Cert/Cubes/`)
and `ClassAExcluded (Gstar avgBase)` (class (a); its completeness statement `QA.classA_complete`,
merged from `lean_qa/`, is in `Erdos811/QA/Complete.lean`).
-/
import Erdos811.Census.Assembly
import Erdos811.Pprime.Main
import Erdos811.Cert.CoverSingles.All

namespace Erdos811

/-- The target statement `erdos811_C6` from the two remaining propositions of the case analysis:
all class (b) cube records excluded, and all class (a) supports excluded for `𝒢*`-averaging
families. -/
theorem erdos811_C6_of_remaining (hcub : Census.ClassBCubesExcluded)
    (hA : Census.ClassAExcluded (Gstar Census.avgBase)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  Census.erdos811_C6_of_parts pprime hcub Cert.CoverSingles.classBSinglesExcluded hA

/-- The conclusion is the statement of the target theorem `erdos811_C6` (`Erdos811/Statement.lean`). -/
example (hcub : Census.ClassBCubesExcluded) (hA : Census.ClassAExcluded (Gstar Census.avgBase)) :
    type_of% @erdos811_C6 := erdos811_C6_of_remaining hcub hA

end Erdos811
