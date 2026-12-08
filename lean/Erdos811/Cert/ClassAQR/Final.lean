/-
`ClassAExcluded (Gstar avgBase)` (lane L-LEAN-QR): lane L-LEAN-STD's `classAExcluded_of_QR`
(`Erdos811/Cert/ClassA/Final.lean`) with `hQR := namedQR_excluded` (the 51 named supports of lane
L-QR, `Erdos811/Cert/ClassAQR/All.lean`) and `hcomp := QA.classA_complete` (lane L-LEAN-QA, merged
into `lean/` by lane L-LEAN-MERGE, `Erdos811/QA/Complete.lean`).
-/
import Erdos811.Cert.ClassAQR.All
import Erdos811.Cert.ClassA.Final
import Erdos811.QA.Complete

namespace Erdos811.Cert.ClassAQR

open Erdos811.Census Erdos811.QA

/-- Class (a) is excluded, from the completeness statement of class (a) alone (`hcomp`, the
statement of `QA.classA_complete`). -/
theorem classAExcluded_of_complete' (hcomp : ∀ S : Finset Cell, ClassA S →
      (Forcing S ∧ ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA) ∨
      (¬ Forcing S ∧ ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨
        gimg g S ∈ namedQR)) :
    ClassAExcluded (Gstar avgBase) :=
  Cert.ClassA.classAExcluded_of_QR namedQR_excluded hcomp

/-- **Class (a) is excluded** (paper §7, Proposition 7.1, class (a)). -/
theorem classAExcluded : ClassAExcluded (Gstar avgBase) :=
  classAExcluded_of_complete' classA_complete

end Erdos811.Cert.ClassAQR
