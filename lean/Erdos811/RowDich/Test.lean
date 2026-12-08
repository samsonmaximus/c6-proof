/-
Negative tests of the row-dichotomy checker (lane L-LEAN-RD): the pair of class 4275 (low region
`-50 t ≥ -51 λ`) is accepted, and every corruption below is rejected.  `#guard` runs the checker
(compiled engine) at elaboration time; no theorem depends on this file.
-/
import Erdos811.RowDich.Check

open Erdos811.Engine Erdos811.Census Erdos811.RowDich

namespace Erdos811.RowDich.Test

def j1 : String := include_str "../../../prover/lanes/LQT/certs/c4275_free_t1los_C1_z22a3_u01v01_none.json"
def l1 : String := include_str "../../.lake/rd/c4275_free_t1los_C1_z22a3_u01v01_none.lrat"
def j2 : String := include_str "../../../prover/lanes/LQT/certs/c4275_free_t1los_C2_t44c5_z22r2.json"
def l2 : String := include_str "../../.lake/rd/c4275_free_t1los_C2_t44c5_z22r2.lrat"

def m : Nat := 35721364727
def F : List (List Col) :=
  [[0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 2, 1], [0, 4, 1], [0, 5, 1], [1, 0, 0], [1, 0, 1],
   [1, 1, 0], [1, 4, 0], [3, 1, 0], [4, 0, 1], [5, 0, 1]]

/-- The string without its last 300 characters. -/
def trunc (s : String) : String := String.ofList (s.toList.take (s.length - 300))

/-- The run of record. -/
def run (j1 l1 j2 l2 : String) (H : List TableHyp) (P : List (Col × Col)) (T : List (Int × Int))
    (Tc Z : Col × Col) (c r a : Col) (F : List (List Col)) : Bool :=
  checkDichRegion j1 l1 j2 l2 m H P T [0, 0, 0, 0, 0, 0] Tc Z c r a F 6

-- accepted
#guard run j1 l1 j2 l2 [thrHyp (-50, -51)] [] [(-50, -51)] (4, 4) (2, 2) 5 2 3 F
-- a truncated LRAT proof of (C1), of (C2)
#guard !run j1 (trunc l1) j2 l2 [thrHyp (-50, -51)] [] [(-50, -51)] (4, 4) (2, 2) 5 2 3 F
#guard !run j1 l1 j2 (trunc l2) [thrHyp (-50, -51)] [] [(-50, -51)] (4, 4) (2, 2) 5 2 3 F
-- the two files exchanged
#guard !run j2 l2 j1 l1 [thrHyp (-50, -51)] [] [(-50, -51)] (4, 4) (2, 2) 5 2 3 F
-- a zero row on fewer types than the file's
#guard !run j1 l1 j2 l2 [thrHyp (-50, -51)] [] [(-50, -51)] (4, 4) (2, 2) 5 2 3 F.tail
-- another colour of the (C1) word, another `r`, another `T`
#guard !run j1 l1 j2 l2 [thrHyp (-50, -51)] [] [(-50, -51)] (4, 4) (2, 2) 5 2 4 F
#guard !run j1 l1 j2 l2 [thrHyp (-50, -51)] [] [(-50, -51)] (4, 4) (2, 2) 5 1 3 F
#guard !run j1 l1 j2 l2 [thrHyp (-50, -51)] [] [(-50, -51)] (5, 5) (2, 2) 5 2 3 F
-- another threshold (a larger region) than the file's
#guard !run j1 l1 j2 l2 [thrHyp (-50, -60)] [] [(-50, -60)] (4, 4) (2, 2) 5 2 3 F
-- a hypothesis that is neither an order pair nor a threshold of the statement
#guard !run j1 l1 j2 l2 [thrHyp (-50, -51)] [] [] (4, 4) (2, 2) 5 2 3 F
-- an order pair whose transposition does not fix the support
#guard !checkDichRegion j1 l1 j2 l2 m [thrHyp (-50, -51)] [(0, 1)] [(-50, -51)]
  [1, 0, 0, 0, 0, 0] (4, 4) (2, 2) 5 2 3 F 6
-- the hexagon test: a type whose six colours repeat on both sides
#guard !dichOk (4, 4) 5 2 3 [[2, 2, 3]]
#guard dichOk (4, 4) 5 2 3 F
-- coverage depth too small for the files
#guard !checkDichRegion j1 l1 j2 l2 m [thrHyp (-50, -51)] [] [(-50, -51)]
  [0, 0, 0, 0, 0, 0] (4, 4) (2, 2) 5 2 3 F 1
-- leaf hypotheses: accepted on the star with four leaves (mask of class 61) for its order pairs,
-- rejected for a pair that is not in `P`, for a non-leaf colour, and on a support without leaves
#guard hypsOk 34647331039 [leafHyp true (1, 2), leafHyp false (3, 4)] [(1, 2), (3, 4)] []
#guard !hypsOk 34647331039 [leafHyp true (1, 3)] [(1, 2), (3, 4)] []
#guard !hypsOk 34647331039 [leafHyp true (1, 5)] [(1, 5)] []
#guard !hypsOk m [leafHyp true (0, 1)] [(0, 1)] []
#guard !leafOk 34647331039 0 && !leafOk 34647331039 5 && leafOk 34647331039 4

end Erdos811.RowDich.Test
