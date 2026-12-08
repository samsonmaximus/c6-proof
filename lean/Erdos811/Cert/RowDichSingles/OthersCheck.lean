/-
Lane L-LEAN-RD.  Checker runs for three of the five "other" single supports of `singlesFinite`
(paper §7, "The remaining 5"): the support of class 10 (one instance with four nodes, no
hypothesis), the star with five leaves and centre (class 2839, one instance with leaf-order
hypotheses) and the star with four leaves and centre (class 61, one row-dichotomy pair with
leaf-order hypotheses).  The other two (class 0, the star with three leaves; class 47637, the
matching pattern) reuse `Cert.star12_check` and `Cert.t3_check`.  Files read in place (md5 in
`prover/lanes/LLEANRD/others.json`), LRAT proofs in `lean/.lake/rd/`.  One `native_decide` per
run.  No Mathlib.
-/
import Erdos811.RowDich.Check

open Erdos811.Engine Erdos811.Census Erdos811.RowDich

namespace Erdos811.Cert.RowDichSingles

def j_f10 : String := include_str "../../../../prover/lanes/LQT/certs/s8_small_32_none.json"
def l_f10 : String := include_str "../../../.lake/rd/s8_small_32_none.lrat"

/-- Class 10 (`LQT/certs/s8_small_32_none.json`, paper §7: "one support by a single instance with
four nodes and no hypothesis"). -/
theorem check_f10 : checkSingleRegion j_f10 l_f10 34630558155 [] [] [] [0, 0, 0, 0, 0, 0] 6 = true := by
  native_decide

def j1_f61 : String := include_str "../../../../prover/lanes/LQT/certs/star_g1_12_ac.json"
def l1_f61 : String := include_str "../../../.lake/rd/star_g1_12_ac.lrat"
def j2_f61 : String := include_str "../../../../prover/lanes/LQT/certs/star_am_34.json"
def l2_f61 : String := include_str "../../../.lake/rd/star_am_34.lrat"

/-- Class 61, the star with four leaves `1, …, 4` and centre (`LQT/certs/star_g1_12_ac.json` (C1),
`LQT/certs/star_am_34.json` (C2); paper §7: "by one row-dichotomy pair with ordering hypotheses on
the leaves").  The hypotheses `D(0,j) ≥ D(0,i)`, `D(j,0) ≥ D(i,0)` for `(i, j) = (1,2), (2,3),
(3,4)` are leaf hypotheses: on this support they say `D(i,i) ≥ D(j,j)`. -/
theorem check_f61 : checkDichRegion j1_f61 l1_f61 j2_f61 l2_f61 34647331039
    [leafHyp true (1, 2), leafHyp false (1, 2), leafHyp true (2, 3), leafHyp false (2, 3),
     leafHyp true (3, 4), leafHyp false (3, 4)]
    [(1, 2), (2, 3), (3, 4)] [] [0, 3, 2, 1, 0, 0]
    (3, 3) (5, 5) 4 5 1
    [[0, 0, 2], [0, 1, 2], [0, 2, 0], [0, 2, 2], [0, 3, 2], [0, 4, 2], [1, 0, 2], [2, 0, 0],
     [2, 0, 2], [2, 2, 0], [3, 0, 2], [4, 0, 2]] 6 = true := by
  native_decide

end Erdos811.Cert.RowDichSingles
