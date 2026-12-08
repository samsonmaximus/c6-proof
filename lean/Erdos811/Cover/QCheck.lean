/-
Covers by regions with *quantities* (lane L-LEAN-QR; paper §5.7 "Covers by regions"; lane L-SND
`CLOSURES.md` §1.2 (O), (Q) and §6.2), computable part.  No Mathlib.  The meaning is in
`Erdos811/Cover/QSound.lean`.

This generalises the order method of `Erdos811/Cover/Check.lean` (`coverOk`) in two ways that the
covers of lane L-QR need:

* the order is an order of a list `Q` of *quantities*, linear forms `∑ c · D(s)` on the cells (the
  diagonal cells, single cells such as `D(0,4)`, sums such as `D(0,3) + D(3,0)`), not only of the
  six diagonal cells; the element `γ` of the stabiliser acts on `Q` (`qmap`: the image of every
  quantity is again one of `Q`, coefficient by coefficient);
* a hypothesis `h` of a region is read *modulo the line sums of the support*: a certificate
  `z = (a, b, c, d, μ, ν)` (`HCert`) says that on the cells `t` of the support
  `d · h(t) - c · (Q[a](t) - Q[b](t)) - μ[t.1] - ν[t.2] ≥ 0`, and `d · κ_h ≤ ∑ μ + ∑ ν`
  (`hcertOk`); so `h` holds for every table with support `S` and all line sums `λ` with
  `Q[a] ≥ Q[b]` (if `c > 0`), or for every such table (if `c = 0`; e.g. `D(g,g) ≥ D(j,j)` for a
  pinned colour `g`).  This is the rewriting of L-SND `translate` with a residual `≥ 0` on `S`
  in place of equality;
* *strict relations* `(a, b, d, μ, ν)` (`SCert`, `scertOk`): `Q[a] > Q[b]` on every such table
  (the same certificate with a positive constant, or a positive residual on a cell of `S`, where
  `D > 0`); orders of `Q` that put `b` before `a` are not examined (in the sorted order of a table
  `a` comes before `b`).  E.g. a pinned colour comes before an active one.

`qcoverOk m Q St regs`: the certificates are valid and for every order `L` of the indices of `Q`
(`permsF`, all permutations) respecting `St`, some `(γ, mp)` (`γ ∈ stabList m`, `mp = qmap γ`) and
some region have all hypotheses holding: `c = 0`, or `mp[a]` comes before (or is) `mp[b]` in `L`.
-/
import Erdos811.Cover.Check

namespace Erdos811.Cover

open Erdos811.Engine Erdos811.Census

/-- A quantity: the linear form `∑ c · D(s)` of a list of cells with coefficients. -/
abbrev Quant := List ((Col × Col) × Int)

/-- The cell `t` is in the support of mask `m`. -/
def inMask (m : Nat) (t : Col × Col) : Bool := m.testBit (6 * t.1.val + t.2.val)

/-- The certificate of a hypothesis of a region: `c = 0` (holds on all tables of the support), or
`Q[a] ≥ Q[b]` implies it (`c > 0`), with the scale `d > 0` and the line multipliers `μ, ν`. -/
structure HCert where
  a : Nat
  b : Nat
  c : Int
  d : Int
  mu : List Int
  nu : List Int

/-- A strict relation `Q[a] > Q[b]` on all tables of the support, with its certificate. -/
structure SCert where
  a : Nat
  b : Nat
  d : Int
  mu : List Int
  nu : List Int

/-- The residual at the cell `t` of `d · h - c · (q₁ - q₂) - μ[row] - ν[column]`. -/
def resid (h : Quant) (d c : Int) (q₁ q₂ : Quant) (mu nu : List Int) (t : Col × Col) : Int :=
  d * coefAt h id t - c * (coefAt q₁ id t - coefAt q₂ id t) - mu.getD t.1.val 0 - nu.getD t.2.val 0

/-- The certificate `z` of the hypothesis `h` is valid on the support of mask `m`. -/
def hcertOk (m : Nat) (Q : List Quant) (h : TableHyp) (z : HCert) : Bool :=
  decide (0 < z.d) && decide (0 ≤ z.c) && (z.mu.length == 6) && (z.nu.length == 6)
    && (z.c == 0 || (decide (z.a < Q.length) && decide (z.b < Q.length)))
    && allCells.all (fun t => !inMask m t ||
        decide (0 ≤ resid h.1 z.d z.c (Q.getD z.a []) (Q.getD z.b []) z.mu z.nu t))
    && decide (z.d * h.2 ≤ z.mu.sum + z.nu.sum)

/-- The certificate of a strict relation is valid on the support of mask `m`. -/
def scertOk (m : Nat) (Q : List Quant) (z : SCert) : Bool :=
  let r := resid [] 0 (-z.d) (Q.getD z.a []) (Q.getD z.b []) z.mu z.nu
  decide (0 < z.d) && (z.mu.length == 6) && (z.nu.length == 6)
    && decide (z.a < Q.length) && decide (z.b < Q.length)
    && allCells.all (fun t => !inMask m t || decide (0 ≤ r t))
    && (decide (0 < z.mu.sum + z.nu.sum)
      || (decide (0 ≤ z.mu.sum + z.nu.sum) && allCells.any fun t => inMask m t && decide (0 < r t)))

/-- The image of the quantity `q` under `(ρ, e)` is the quantity `q'` (coefficient by coefficient). -/
def qimgOk (ρ : List Col) (e : Bool) (q q' : Quant) : Bool :=
  allCells.all fun t => coefAt q (actC ρ e) t == coefAt q' id t

/-- The action of `(ρ, e)` on the indices of `Q`: the index of the image of each quantity (`Q.length`
if it is not in `Q`). -/
def qmap (Q : List Quant) (ρ : List Col) (e : Bool) : List Nat :=
  Q.map fun q => ((List.range Q.length).find? fun j => qimgOk ρ e q (Q.getD j [])).getD Q.length

/-- All permutations of a list (of length at most `n`). -/
def permsF : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, l => l.flatMap fun x => (permsF n (l.erase x)).map (x :: ·)

/-- **The cover check with quantities** (see the module comment). -/
def qcoverOk (m : Nat) (Q : List Quant) (St : List SCert) (regs : List (List TableHyp × List HCert)) :
    Bool :=
  let n := Q.length
  let G := ((stabList m).map fun g => (g, qmap Q g.1 g.2)).filter fun gm => gm.2.all (· < n)
  St.all (scertOk m Q)
    && regs.all (fun r => (r.1.length == r.2.length) && (r.1.zip r.2).all fun p => hcertOk m Q p.1 p.2)
    && (permsF n (List.range n)).all fun L =>
      !(St.all fun z => decide (L.idxOf z.a < L.idxOf z.b))
        || G.any fun gm => regs.any fun r => r.2.all fun z =>
          z.c == 0 || decide (L.idxOf (gm.2.getD z.a 0) ≤ L.idxOf (gm.2.getD z.b 0))

end Erdos811.Cover
