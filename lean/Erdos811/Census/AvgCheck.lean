/-
The checker run for a single support of class (b) closed for sample families by six averaging
instances (paper §6.3, the scheme `S(θ)`; Theorem 6.2), possibly with order hypotheses on the
diagonal (paper §5.7: "the diagonal cells are ordered by the transpositions of colours that map
`S` to itself").  No Mathlib: the certificate modules that hold the `native_decide` import only
this file and the engine.

* `cellsOfMask m`: the cells of the mask `m` (bit `6a + b` for the cell `(a, b)`) in increasing
  order, the order of the support lists of the certificate files;
* `diagHyp (i, j)`: the hypothesis `D(i,i) - D(j,j) ≥ 0` of a file;
* `diagPairsOk m P`: for each pair `(i, j)` of `P`, `i ≠ j`, the transposition of the colours `i`,
  `j` maps the support to itself, and `i, j` do not occur in the later pairs;
* `checkAvgClass`: the six averaging instances (`checkCertAvg`, one for each colour of the
  coverage word) and `diagPairsOk`.
-/
import Erdos811.Engine.Cert

namespace Erdos811.Census

open Erdos811.Engine

/-- The cells of the mask `m`, in the order `(0,0), (0,1), …, (5,5)`. -/
def cellsOfMask (m : Nat) : List (Col × Col) :=
  (List.finRange 6).flatMap fun a =>
    (List.finRange 6).filterMap fun b => if m.testBit (6 * a.val + b.val) then some (a, b) else none

/-- The transposition of the colours `i` and `j`. -/
def swapC (i j : Col) (x : Col) : Col := if x = i then j else if x = j then i else x

/-- The hypothesis `D(i,i) - D(j,j) ≥ 0`, as in the files. -/
def diagHyp (p : Col × Col) : TableHyp := ([((p.1, p.1), 1), ((p.2, p.2), -1)], 0)

/-- The pairs `P` of order hypotheses are admissible for the support `m`. -/
def diagPairsOk (m : Nat) : List (Col × Col) → Bool
  | [] => true
  | (i, j) :: P =>
    (i != j) &&
    ((List.finRange 6).all fun a => (List.finRange 6).all fun b =>
      m.testBit (6 * a.val + b.val) == m.testBit (6 * (swapC i j a).val + (swapC i j b).val)) &&
    (P.all fun q => q.1 != i && q.1 != j && q.2 != i && q.2 != j) &&
    diagPairsOk m P

/-- The six averaging instances of a support `m` with order hypotheses `P`. -/
def checkAvgClass (jsons lrats : Col → String) (m : Nat) (P : List (Col × Col)) (σ : Col × Col)
    (g : Col → Col → Col → Int) (kn kd c : Int) (R C : List Int) (d : Nat) : Bool :=
  ((List.finRange 6).all fun a =>
    checkCertAvg (jsons a) (lrats a) (cellsOfMask m) (P.map diagHyp) σ a g kn kd c R C d) &&
  diagPairsOk m P

/-! ### Regions with a threshold on `t = Σ_a D(a,a)` and order hypotheses (scheme `S(θ)`) -/

/-- The hypothesis `k Σ_a D(a,a) ≥ κ λ` (`t = (k, κ)`), as in the files (`50 t ≥ 51 λ`,
`50 t ≥ 102 λ`, `-50 t ≥ -51 λ`, …). -/
def thrHyp (t : Int × Int) : TableHyp := ((List.finRange 6).map fun a => ((a, a), t.1), t.2)

/-- The transposition of `i` and `j` maps the support of mask `m` to itself. -/
def swapFixes (m : Nat) (i j : Col) : Bool :=
  (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
    m.testBit (6 * a.val + b.val) == m.testBit (6 * (swapC i j a).val + (swapC i j b).val)

/-- Every order pair `(i, j)` of `P` has its transposition in the stabiliser of the support and
`w i > w j` for the weights `w` (so the pairs are acyclic). -/
def orderOk (m : Nat) (w : List Int) (P : List (Col × Col)) : Bool :=
  P.all fun p => swapFixes m p.1 p.2 && decide (w.getD p.2.val 0 < w.getD p.1.val 0)

/-- The six averaging instances of a support `m` with order hypotheses `P` followed by the
threshold hypotheses `T` (the order of the files). -/
def checkAvgRegion (jsons lrats : Col → String) (m : Nat) (P : List (Col × Col))
    (T : List (Int × Int)) (w : List Int) (σ : Col × Col) (g : Col → Col → Col → Int)
    (kn kd c : Int) (R C : List Int) (d : Nat) : Bool :=
  ((List.finRange 6).all fun a =>
    checkCertAvg (jsons a) (lrats a) (cellsOfMask m) (P.map diagHyp ++ T.map thrHyp) σ a g kn kd c
      R C d) &&
  orderOk m w P

end Erdos811.Census
