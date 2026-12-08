/-
The P′ checker, computable part: the cube of a support `Q` (paper `rainbow_c6.tex` §8.3, "The cubes of
cases (i) and (ii)"), as a clause builder, and the checker `checkCube`.

This file imports no Mathlib.  What the clauses mean, and why every clause the builder produces holds for
a configuration, is in `Erdos811/Pprime/Sound.lean`.

Design.
* A clause is produced only by `build cd d` from a *descriptor* `d : PDesc`.  The builder checks the
  index bounds and the local side condition of the clause family (for example that the six colours of a
  rainbow clause are distinct).  Every clause it produces is sound for every choice of the indices,
  so which descriptors a certificate lists is irrelevant for soundness.  The untrusted emitter
  (`Erdos811/Pprime/Emit.lean`) lists the clause families of L-PH's encoder `indep.py` in the modes of
  record; a certificate lists only the clauses of an UNSAT core.
* Variables are numbered by arithmetic (no table): word indices `< 128`, named rows `< 64`, and the four
  kinds of variables are told apart by the residue mod 4.  `qn`, `rn`, `tn`, `en` are 0-based variable
  numbers (the DIMACS variable is one more).
-/
import Std
import Erdos811.Lrat
import Erdos811.Masks

namespace Erdos811.Pp

/-- The colour `a mod 6`. -/
def col (a : Nat) : Fin 6 := ⟨a % 6, Nat.mod_lt _ (by decide)⟩

/-- The six colours. -/
def allCols : List (Fin 6) := List.finRange 6

/-- The 36 cells. -/
def allCells : List (Fin 6 × Fin 6) := allCols.flatMap fun a => allCols.map fun b => (a, b)

/-- Membership of the colour `c` in the set of colours with bit mask `A`. -/
def bitIn (A : Nat) (c : Fin 6) : Bool := A.testBit c.val

/-- The number of colours in the set with bit mask `A`. -/
def popc (A : Nat) : Nat := (allCols.filter (bitIn A)).length

/-- The data of a cube: the cells of `Q = supp D_uv` (named row number `x` is the cell `Q[x]`), the
witness classes (indices `< 10` of `maskSets`; witness number `k` is the word `2 + k`), the flag `two`
(case (ii): every pair of words has at least two common splits), and the mode of the emitter
(`0` = `puv`, `1` = `pcore`; not used by the checker). -/
structure CubeData where
  Q : List (Fin 6 × Fin 6)
  wits : List Nat
  two : Bool
  mode : Nat
  deriving Inhabited, Repr

/-- Word index of the coverage word of colour `c` for the named row number `x`. -/
def covIdx (cd : CubeData) (x : Nat) (c : Fin 6) : Nat := 2 + cd.wits.length + 6 * x + c.val

/-! ### Variables -/

/-- "The cell `(a, b)` of the table of the words `i, j` is present."  The two orientations of a pair are
the same variable. -/
def qn (i j : Nat) (a b : Fin 6) : Nat :=
  if i ≤ j then 4 * ((i * 128 + j) * 36 + a.val * 6 + b.val)
  else 4 * ((j * 128 + i) * 36 + b.val * 6 + a.val)

/-- "The word `i` has colour `c` at the named row `x`." -/
def rn (x i : Nat) (c : Fin 6) : Nat := 1 + 4 * ((x * 128 + i) * 6 + c.val)

/-- "The type `(a, b, c)` is present in `(u, v, w)`." -/
def tn (w : Nat) (a b c : Fin 6) : Nat := 2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)

/-- "The support of the table of the words `i, j` lies in mask `s`." -/
def en (i j s : Nat) : Nat := 3 + 4 * ((i * 128 + j) * 20 + s)

/-- The positive DIMACS literal of the 0-based variable `n`. -/
def pos (n : Nat) : Int := ((n + 1 : Nat) : Int)

/-- The negative DIMACS literal of the 0-based variable `n`. -/
def neg (n : Nat) : Int := -((n + 1 : Nat) : Int)

/-! ### Clause descriptors -/

/-- Clause descriptors, one constructor per clause shape (paper §8.3; the letters are the paper's). -/
inductive PDesc where
  /-- (S) the cell `(a, b)` of `D_uv` is present iff it is in `Q` -/
  | S (a b : Nat)
  /-- (M) row `a` of `D_ij` has a present cell -/
  | Mr (i j a : Nat)
  /-- (M) column `a` of `D_ij` has a present cell -/
  | Mc (i j a : Nat)
  /-- (H) Hall clause for colour sets with masks `A`, `C`, `|A| = |C|`: the cell number `x` (`x = 6a + b`)
  of `A × Cᶜ` (`side = 0`) or of `Aᶜ × C` (`side ≠ 0`) implies a present cell on the other side -/
  | H (i j A C x side : Nat)
  /-- (RF) no rainbow hexagon on the words `i, j, l`; `p` lists the six colours in base 6 -/
  | RF (i j l p : Nat)
  /-- (V) witness number `k`: a present cell of `D_{u z}` outside (`side = 0`) or inside the `+` mask -/
  | V (k side : Nat)
  /-- (R) the word `i` has some colour at the named row `x` -/
  | R1 (x i : Nat)
  /-- (R) the word `i` has not both colours `c ≠ d` at `x` -/
  | R2 (x i c d : Nat)
  /-- (R) `u` has colour `a` at `x_{ab}` -/
  | Ru (x : Nat)
  /-- (R) `v` has colour `b` at `x_{ab}` -/
  | Rv (x : Nat)
  /-- (R) colours `c, d` of the words `i, j` at `x` give a present cell -/
  | Rq (x i j c d : Nat)
  /-- (C) the coverage word of colour `c` has colour `c` at `x` -/
  | C (x c : Nat)
  /-- (T) a present type `(a, b, c)` of `(u, v, w)` projects to `D_uv` (`k = 0`), `D_uw` (`k = 1`),
  `D_vw` (otherwise) -/
  | Tp (w a b c k : Nat)
  /-- (T) a present cell of `D_uv` (`k = 0`), `D_uw` (`k = 1`), `D_vw` (otherwise) extends to a type -/
  | Tx (w a b k : Nat)
  /-- (T) the colours at a named row give a present type -/
  | Tr (x w c : Nat)
  /-- (SC) mask `s` excludes the cell `(a, b)` outside it -/
  | Es (i j s a b : Nat)
  /-- (SC) the pair `i, j` is sc: one of the 20 masks -/
  | Ea (i j : Nat)
  /-- (SC, case (ii)) a mask of a class other than `t` -/
  | Et (i j t : Nat)
  deriving Inhabited, Repr

/-- The cells of `Q` and `Qᶜ` as literals of the pair `0, 1`. -/
def sClause (cd : CubeData) (a b : Fin 6) : List Int :=
  if cd.Q.contains (a, b) then [pos (qn 0 1 a b)] else [neg (qn 0 1 a b)]

/-- The six colours of a rainbow descriptor. -/
def rfCols (p : Nat) : List (Fin 6) :=
  [col p, col (p / 6), col (p / 36), col (p / 216), col (p / 1296), col (p / 7776)]

/-- The rainbow clause of the words `i, j, l` and the colours `a, …, f`. -/
def rfClause (i j l : Nat) : List (Fin 6) → Option (List Int)
  | [a, b, c, d, e, f] =>
    if [a, b, c, d, e, f].Nodup then some [neg (qn i l a f), neg (qn i j b c), neg (qn j l d e)]
    else none
  | _ => none

/-- The Hall clause. -/
def hClause (i j A C x side : Nat) : Option (List Int) :=
  let a := col (x / 6)
  let b := col x
  if side = 0 then
    if bitIn A a && !bitIn C b then
      some (neg (qn i j a b) ::
        (allCells.filter fun p => !bitIn A p.1 && bitIn C p.2).map fun p => pos (qn i j p.1 p.2))
    else none
  else
    if !bitIn A a && bitIn C b then
      some (neg (qn i j a b) ::
        (allCells.filter fun p => bitIn A p.1 && !bitIn C p.2).map fun p => pos (qn i j p.1 p.2))
    else none

/-- The witness clause. -/
def vClause (cd : CubeData) (k side : Nat) : Option (List Int) :=
  match cd.wits[k]? with
  | some s =>
    if s < 10 ∧ 2 + k < 128 then
      if side = 0 then
        some ((allCells.filter fun p => inB s p.1 != inB s p.2).map fun p => pos (qn 0 (2 + k) p.1 p.2))
      else
        some ((allCells.filter fun p => inB s p.1 == inB s p.2).map fun p => pos (qn 0 (2 + k) p.1 p.2))
    else none
  | none => none

/-- The clause of a descriptor, or `none` if a bound or a side condition fails. -/
def build (cd : CubeData) : PDesc → Option (List Int)
  | .S a b => some (sClause cd (col a) (col b))
  | .Mr i j a =>
    if i < 128 ∧ j < 128 then some (allCols.map fun b => pos (qn i j (col a) b)) else none
  | .Mc i j a =>
    if i < 128 ∧ j < 128 then some (allCols.map fun b => pos (qn i j b (col a))) else none
  | .H i j mA mC x side =>
    if i < 128 ∧ j < 128 ∧ popc mA = popc mC then hClause i j mA mC x side else none
  | .RF i j l p => if i < 128 ∧ j < 128 ∧ l < 128 then rfClause i j l (rfCols p) else none
  | .V k side => vClause cd k side
  | .R1 x i => if x < 64 ∧ i < 128 then some (allCols.map fun c => pos (rn x i c)) else none
  | .R2 x i c d =>
    if x < 64 ∧ i < 128 ∧ col c ≠ col d then some [neg (rn x i (col c)), neg (rn x i (col d))]
    else none
  | .Ru x =>
    match cd.Q[x]? with
    | some ab => if x < 64 then some [pos (rn x 0 ab.1)] else none
    | none => none
  | .Rv x =>
    match cd.Q[x]? with
    | some ab => if x < 64 then some [pos (rn x 1 ab.2)] else none
    | none => none
  | .Rq x i j c d =>
    if x < 64 ∧ i < 128 ∧ j < 128 then
      some [neg (rn x i (col c)), neg (rn x j (col d)), pos (qn i j (col c) (col d))]
    else none
  | .C x c =>
    match cd.Q[x]? with
    | some ab =>
      if x < 64 ∧ col c ≠ ab.1 ∧ col c ≠ ab.2 ∧ covIdx cd x (col c) < 128 then
        some [pos (rn x (covIdx cd x (col c)) (col c))]
      else none
    | none => none
  | .Tp w a b c k =>
    if w < 128 then
      if k = 0 then some [neg (tn w (col a) (col b) (col c)), pos (qn 0 1 (col a) (col b))]
      else if k = 1 then some [neg (tn w (col a) (col b) (col c)), pos (qn 0 w (col a) (col c))]
      else some [neg (tn w (col a) (col b) (col c)), pos (qn 1 w (col b) (col c))]
    else none
  | .Tx w a b k =>
    if w < 128 then
      if k = 0 then some (neg (qn 0 1 (col a) (col b)) :: allCols.map fun c => pos (tn w (col a) (col b) c))
      else if k = 1 then
        some (neg (qn 0 w (col a) (col b)) :: allCols.map fun c => pos (tn w (col a) c (col b)))
      else some (neg (qn 1 w (col a) (col b)) :: allCols.map fun c => pos (tn w c (col a) (col b)))
    else none
  | .Tr x w c =>
    match cd.Q[x]? with
    | some ab =>
      if x < 64 ∧ w < 128 then some [neg (rn x w (col c)), pos (tn w ab.1 ab.2 (col c))] else none
    | none => none
  | .Es i j s a b =>
    if i < 128 ∧ j < 128 ∧ s < 20 ∧ inMask s (col a) (col b) = false then
      some [neg (en i j s), neg (qn i j (col a) (col b))]
    else none
  | .Ea i j => if i < 128 ∧ j < 128 then some ((List.range 20).map fun s => pos (en i j s)) else none
  | .Et i j t =>
    if cd.two = true ∧ i < 128 ∧ j < 128 then
      some (((List.range 20).filter fun s => s % 10 != t).map fun s => pos (en i j s))
    else none

/-! ### Reading descriptors -/

/-- A descriptor from a line of numbers: the constructor number (in the order of `PDesc`), then its
arguments.  Untrusted: any descriptor is sound. -/
def descOfNats : List Nat → Option PDesc
  | [0, a, b] => some (.S a b)
  | [1, i, j, a] => some (.Mr i j a)
  | [2, i, j, a] => some (.Mc i j a)
  | [3, i, j, mA, mC, x, s] => some (.H i j mA mC x s)
  | [4, i, j, l, p] => some (.RF i j l p)
  | [5, k, s] => some (.V k s)
  | [6, x, i] => some (.R1 x i)
  | [7, x, i, c, d] => some (.R2 x i c d)
  | [8, x] => some (.Ru x)
  | [9, x] => some (.Rv x)
  | [10, x, i, j, c, d] => some (.Rq x i j c d)
  | [11, x, c] => some (.C x c)
  | [12, w, a, b, c, k] => some (.Tp w a b c k)
  | [13, w, a, b, k] => some (.Tx w a b k)
  | [14, x, w, c] => some (.Tr x w c)
  | [15, i, j, s, a, b] => some (.Es i j s a b)
  | [16, i, j] => some (.Ea i j)
  | [17, i, j, t] => some (.Et i j t)
  | _ => none

/-- The line of numbers of a descriptor (inverse of `descOfNats`; used by the emitter). -/
def PDesc.toNats : PDesc → List Nat
  | .S a b => [0, a, b]
  | .Mr i j a => [1, i, j, a]
  | .Mc i j a => [2, i, j, a]
  | .H i j mA mC x s => [3, i, j, mA, mC, x, s]
  | .RF i j l p => [4, i, j, l, p]
  | .V k s => [5, k, s]
  | .R1 x i => [6, x, i]
  | .R2 x i c d => [7, x, i, c, d]
  | .Ru x => [8, x]
  | .Rv x => [9, x]
  | .Rq x i j c d => [10, x, i, j, c, d]
  | .C x c => [11, x, c]
  | .Tp w a b c k => [12, w, a, b, c, k]
  | .Tx w a b k => [13, w, a, b, k]
  | .Tr x w c => [14, x, w, c]
  | .Es i j s a b => [15, i, j, s, a, b]
  | .Ea i j => [16, i, j]
  | .Et i j t => [17, i, j, t]

/-- The descriptors of a text with one descriptor per line (numbers separated by spaces).  Lines that are
not descriptors are skipped. -/
def parseDescs (s : String) : List PDesc :=
  (s.splitOn "\n").filterMap fun line =>
    descOfNats (((line.splitOn " ").filter (· ≠ "")).filterMap String.toNat?)

/-! ### The checker -/

/-- The clause set of the descriptors `ds` for the cube `cd`. -/
def cubeClauses (cd : CubeData) (ds : List PDesc) : List (List Int) := ds.filterMap (build cd)

/-- The checker: the LRAT proof `lrat` refutes the clause set that Lean builds from the descriptors. -/
def checkCube (cd : CubeData) (ds : List PDesc) (lrat : String) : Bool :=
  Std.Tactic.BVDecide.Reflect.verifyCert (cnfOfDimacs (cubeClauses cd ds)) lrat

end Erdos811.Pp
