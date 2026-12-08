/-
`ClassAExcluded (Gstar avgBase)` from the completeness statement of class (a) and the 51 named
supports of lane L-QR (lane L-LEAN-STD).  Everything else of class (a) is proved: the 737,103
standard images of record, the 355 forcing cubes and the 179 listed supports by the batches of
standard instances (`Erdos811/Cert/ClassA/All.lean`, paper Theorem 5.11), the 3 named supports of
lane L-QD by single instances with leaf hypotheses (`StarsQD.lean`).

Remaining: `hQR` (the 51 L-QR trees, region covers with conditional words), and `hcomp`, which is
the statement of lean_qa's `classA_complete` (`lean_qa/Erdos811/QA/Complete.lean`; the lists are the
same constants after the merge of lean_qa, `scripts/std_check_qa_copies.sh`).
-/
import Erdos811.Cert.ClassA.All
import Erdos811.Cert.ClassA.StarsQD

namespace Erdos811.Cert.ClassA

open Erdos811.Census Erdos811.QA Erdos811.Std

/-- **Class (a) is excluded**, given the completeness of class (a) (`hcomp`, the statement of
lean_qa's `classA_complete`) and the exclusion of the 51 named supports of lane L-QR (`hQR`). -/
theorem classAExcluded_of_QR (hQR : ∀ S ∈ namedQR, Excluded (suppTables S))
    (hcomp : ∀ S : Finset Cell, ClassA S →
      (Forcing S ∧ ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA) ∨
      (¬ Forcing S ∧ ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨
        gimg g S ∈ namedQR)) :
    ClassAExcluded (Gstar avgBase) :=
  classAExcluded_of_named namedQD_excluded hQR hcomp

end Erdos811.Cert.ClassA
