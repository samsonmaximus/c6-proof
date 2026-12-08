/-
The row dichotomy (paper §5.6, Proposition 5.6 `prop:dich`; sources `prover/lanes/LQR/RPROOF3.md`,
`prover/lanes/LQT/TPROOF.md`), computable part: the checker of a pair of certificate files
(C1), (C2) on one region of tables.  No Mathlib: the modules with the `native_decide` runs import
only this file and the engine.  The meaning is in `Erdos811/RowDich/Sound.lean`.

* `checkCertC1`: an instance (C1): the coverage word number `0` is a word under the root on the
  cell `Z` with colour `a`, its node is node `1` with the words `u, v, w`; the only mixed row is the
  zero row `-Σ_{τ ∈ F} μ_1(τ) ≥ 0` (all types of length 3); the instance may have further coverage
  words (they are chosen by covering).
* `dichOk`: the hexagon step (d) of the proof of Proposition 5.6, type by type: for every type
  `τ = (s₁, s₂, s₃)` of `F`, the six colours `s₁, x', c, r, a, s₃` or the six colours
  `s₂, y', c, r, a, s₃` are distinct (`T = (x', y')`).  This is weaker than the paper's description
  of `F′ ⊆ F` by the `u`-side and `v`-side pairs (and implied by it); it is exactly what step (d)
  uses.
* `checkDich`: (C1), (C2) (`checkCertZ` of the engine), `T ∈ S` and `dichOk`.
* `checkDichRegion`: the support is the mask `m`, the hypotheses `H` of the files are order
  hypotheses `D(i,i) ≥ D(j,j)` from `P` (admissible: `orderOk`, as for the averaging regions) or
  thresholds from `T`.
-/
import Erdos811.Engine.Cert
import Erdos811.Census.AvgCheck

namespace Erdos811.RowDich

open Erdos811.Engine Erdos811.Census

/-- The zero row of (C1) on node `1` for the set of types `F`: `-Σ_{τ∈F} μ_1(τ) ≥ 0`. -/
def zeroRow (F : List (List Col)) : Row := ⟨F.map fun τ => ((1 : Nat), τ, (-1 : Int)), 0⟩

/-- The checker of an instance (C1) of the row dichotomy. -/
def checkCertC1 (json lrat : String) (S : List (Col × Col)) (H : List TableHyp) (Z : Col × Col)
    (a : Col) (F : List (List Col)) (d : Nat) : Bool :=
  match loadCert json with
  | .ok L =>
    decide (L.I.S = S) && decide (L.I.pos = S) && decide (L.I.hyps.toList = H.map TableHyp.toRow)
      && decide ((L.I.defs[0]?).map (fun w => (w.base, w.col)) = some ([(0, Z.1), (1, Z.2)], a))
      && decide (L.I.W 1 = [0, 1, wix L.k 0])
      && decide (L.I.mrows.toList = [zeroRow F])
      && F.all (fun τ => τ.length == 3)
      && check L.I d (descs L.I) L.cuts lrat
  | .error _ => false

/-- The hexagon of step (d) for the type `τ` exists on the `u`-side or on the `v`-side. -/
def hexOk (T : Col × Col) (c r a : Col) (τ : List Col) : Bool :=
  decide [τ.getD 0 0, T.1, c, r, a, τ.getD 2 0].Nodup
    || decide [τ.getD 1 0, T.2, c, r, a, τ.getD 2 0].Nodup

/-- Step (d) for all types of the zero row of (C1). -/
def dichOk (T : Col × Col) (c r a : Col) (F : List (List Col)) : Bool := F.all (hexOk T c r a)

/-- **The checker of a row-dichotomy pair** (paper Proposition 5.6): the files `j1` (C1) and `j2`
(C2) with LRAT proofs `l1`, `l2`, support `S`, hypotheses `H`; (C2) covers `T` in colour `c` and has
the zero row of the type `(Z, r)`; (C1) covers `Z` in colour `a` and has the zero row on `F`. -/
def checkDich (j1 l1 j2 l2 : String) (S : List (Col × Col)) (H : List TableHyp) (T Z : Col × Col)
    (c r a : Col) (F : List (List Col)) (d : Nat) : Bool :=
  S.contains T && dichOk T c r a F && checkCertZ j2 l2 S H T c Z r d
    && checkCertC1 j1 l1 S H Z a F d

/-- A *leaf hypothesis* for the order pair `(i, j)`: `D(0,j) - D(0,i) ≥ 0` (`col = true`) or
`D(j,0) - D(i,0) ≥ 0` (`col = false`), as in the star files of record. -/
def leafHyp (col : Bool) (p : Col × Col) : TableHyp :=
  if col then ([((0, p.2), 1), ((0, p.1), -1)], 0) else ([((p.2, 0), 1), ((p.1, 0), -1)], 0)

/-- The colour `x ≠ 0` is a *leaf* of the support of mask `m`: the column `x` has exactly the cells
`(0,x), (x,x)` and the row `x` exactly the cells `(x,0), (x,x)`.  Then for tables of balanced
words with this support `D(0,x) = D(x,0) = λ - D(x,x)`, so a leaf hypothesis for `(i, j)` is the
order hypothesis `D(i,i) ≥ D(j,j)`. -/
def leafOk (m : Nat) (x : Col) : Bool :=
  (x != 0) && (List.finRange 6).all fun a =>
    m.testBit (6 * a.val + x.val) == (a == 0 || a == x)
      && m.testBit (6 * x.val + a.val) == (a == 0 || a == x)

/-- Every hypothesis of `H` is an order hypothesis of `P`, a leaf hypothesis of a pair of `P` of
leaves of the support of mask `m`, or a threshold of `T`. -/
def hypsOk (m : Nat) (H : List TableHyp) (P : List (Col × Col)) (T : List (Int × Int)) : Bool :=
  H.all fun t => (P.map diagHyp).contains t || (T.map thrHyp).contains t
    || P.any fun p => leafOk m p.1 && leafOk m p.2 && (t == leafHyp true p || t == leafHyp false p)

/-- **The checker of a row-dichotomy pair on a region** `t`-thresholds `T` of the support of mask
`m`, with order hypotheses `P` (weights `w`). -/
def checkDichRegion (j1 l1 j2 l2 : String) (m : Nat) (H : List TableHyp) (P : List (Col × Col))
    (T : List (Int × Int)) (w : List Int) (Tc Z : Col × Col) (c r a : Col) (F : List (List Col))
    (d : Nat) : Bool :=
  orderOk m w P && hypsOk m H P T && checkDich j1 l1 j2 l2 (cellsOfMask m) H Tc Z c r a F d

/-- **The checker of a single instance on a region** (paper Theorem 5.3(ii) with the order of
§5.7): an instance without mixed rows with support the mask `m` and hypotheses `H` as in
`checkDichRegion`. -/
def checkSingleRegion (json lrat : String) (m : Nat) (H : List TableHyp) (P : List (Col × Col))
    (T : List (Int × Int)) (w : List Int) (d : Nat) : Bool :=
  orderOk m w P && hypsOk m H P T && checkCertH json lrat (cellsOfMask m) H d

end Erdos811.RowDich
