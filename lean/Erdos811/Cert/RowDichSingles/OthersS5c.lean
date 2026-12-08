/-
Lane L-LEAN-RD.  Checker run for the star with five leaves and centre (class 2839 of
`singlesFinite`; paper §7: "the star supports with three and with five leaves and the centre cell
`(0,0)`, by one instance each with an ordering hypothesis on the leaves").  File
`LQD/certs/starlem_12_12345c_both_hand_vcol.json` (md5 5885c36c4ce564e128a31f775205424a), 7,918
cuts with their images; LRAT proof (95 MB, by kissat: `scripts/rd_lrat_kissat.sh`) in
`lean/.lake/rd/`.  One `native_decide`; the compiled checker takes about 2 minutes.  No Mathlib.
-/
import Erdos811.RowDich.Check

open Erdos811.Engine Erdos811.Census Erdos811.RowDich

namespace Erdos811.Cert.RowDichSingles

def j_f2839 : String :=
  include_str "../../../../prover/lanes/LQD/certs/starlem_12_12345c_both_hand_vcol.json"
def l_f2839 : String := include_str "../../../.lake/rd/starlem_12_12345c_both_hand_vcol.lrat"

/-- Class 2839, the star with leaves `1, …, 5` and centre: the file's hypotheses are the leaf
hypotheses `D(0,j) ≥ D(0,i)`, `D(j,0) ≥ D(i,0)` for `i ∈ {1, 2}`, `j ∈ {3, 4, 5}`. -/
theorem check_f2839 : checkSingleRegion j_f2839 l_f2839 35721072895
    [leafHyp true (1, 3), leafHyp true (2, 3), leafHyp false (1, 3), leafHyp false (2, 3),
     leafHyp true (1, 4), leafHyp true (2, 4), leafHyp false (1, 4), leafHyp false (2, 4),
     leafHyp true (1, 5), leafHyp true (2, 5), leafHyp false (1, 5), leafHyp false (2, 5)]
    [(1, 3), (2, 3), (1, 4), (2, 4), (1, 5), (2, 5)] [] [0, 1, 1, 0, 0, 0] 6 = true := by
  native_decide

end Erdos811.Cert.RowDichSingles
