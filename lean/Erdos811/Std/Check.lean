/-
The standard instances of class (a) with the support left free (paper §5.5, Theorem 5.11), as
instances of the certificate engine (`Erdos811/Engine/Defs.lean`), lane L-LEAN-STD.

Paper §5.5 defines, for a standard cell, the three-word clause set `F_std` (words `u, v, s`, the
word `s` covering the standard cell `(a, b)` in colour `c`) and the four-word clause set (words
`u, v, s₁, s₂`, the pair `s₁, s₂` covering `(a, b)` in colours `c₁, c₂` together), with cuts
given by integer vectors.  Here both are written as engine instances with the support free
(`S` = all 36 cells, `pos = []`, as the universal instances of `Erdos811/Engine/Cube.lean`):

* three words: one coverage word (index 2) on the class of the root type `[a, b]` with colour
  `c`, *conditional* on `A 0 [a, b]` (so no cell has to be present); node 1 = `[u, v, s]` with
  requirement `(a, b, c)`;
* four words: coverage word 2 as above with colour `c₁`, and coverage word 3 on the class of the
  coverage type `(a, b, c₁)` of word 2 with colour `c₂` (paper Remark 3.7, `2 + 2 - 1 = 3`);
  nodes 1 = `[u, v, s₁]`, 2 = `[u, v, s₂]`, 3 = `[u, v, s₁, s₂]` with the restrictions of the
  standard type `(a, b, c₁, c₂)` as requirements.

A cut vector of the pools of record (lane L-QH, `uni2_state/engine.pkl`, `uni4_state/engine4.pkl`,
`qa_state/state_af.pkl`; format of `r45lib.py`) becomes an engine cut: the balance multipliers
`y_i` on the node of the scope, `z₀` on its requirement, the cell multipliers `z(x, y)` as a
marginal multiplier to the root together with the positivity multiplier `ζ = z` at the root
(so `g₀ = 0` at the root and the guard of the cell is the literal `¬A 0 [x, y]`), and the
agreement multipliers `ω`.  A four-word cut on a scope without `u` or without `v` is put on the
node of all four words (its requirement is the whole standard type, so `z₀` multiplies the mass
of the standard type and not of its restriction: a stronger valid clause).

The clause set is the engine's (`Engine.clauseSet` with the descriptors of `descsU true`); with
`rule = false` (the unit `¬m` of the paper, levels S1, S2, the level-1 cubes) the clauses of the
rule of record (`.record`, `.sel`) are left out, as in Theorem 5.11 (i).  Soundness
(`Erdos811/Std/Sound.lean`) is `Engine.no_record_of_checkBatch`: nothing here is trusted, the
functions only build the input of `Engine.checkBatch`.

No Mathlib; compiled to native code (library `Erdos811Std` of `lakefile.toml`).
-/
import Erdos811.Engine.Cert
import Erdos811.LratZ

namespace Erdos811.Std

open Erdos811.Engine

/-- All 36 cells, row by row. -/
def cellsAll : List (Col × Col) :=
  (List.finRange 6).flatMap fun a => (List.finRange 6).map fun b => (a, b)

/-! ### The instances -/

/-- The three-word standard instance of the standard cell `(a, b; c)`. -/
def inst3 (a b c : Col) : Inst 1 :=
  { S := cellsAll, pos := [], hyps := #[], mrows := #[]
    defs := #[{ base := [(0, a), (1, b)], col := c, just := .trig 0 [a, b], guard := [(0, [a, b])] }]
    nodes := #[{ ws := [0, 1], req := none, parents := [] },
               { ws := [0, 1, 2], req := some ([a, b, c], 0), parents := [0] }] }

/-- The four-word standard instance of the standard cell `(a, b; c₁, c₂)`. -/
def inst4 (a b c1 c2 : Col) : Inst 2 :=
  { S := cellsAll, pos := [], hyps := #[], mrows := #[]
    defs := #[{ base := [(0, a), (1, b)], col := c1, just := .trig 0 [a, b], guard := [(0, [a, b])] },
              { base := [(0, a), (1, b), (2, c1)], col := c2, just := .marg 0, guard := [(0, [a, b])] }]
    nodes := #[{ ws := [0, 1], req := none, parents := [] },
               { ws := [0, 1, 2], req := some ([a, b, c1], 0), parents := [0] },
               { ws := [0, 1, 3], req := some ([a, b, c2], 1), parents := [0] },
               { ws := [0, 1, 2, 3], req := some ([a, b, c1, c2], 1), parents := [1, 2] }] }

/-! ### The cuts -/

/-- Six integers of `v` from position `o`, as a function of the colour. -/
def vec6 (v : Array Int) (o : Nat) : Col → Int := fun x => v.getD (o + x.val) 0

/-- The cell multipliers `z(x, y)` (36 integers of `v` from position `o`): a marginal multiplier
of node `n` to the root and the positivity multipliers `ζ = z` at the root. -/
def cellPart {k : Nat} (n : Nat) (v : Array Int) (o : Nat) : List (MargT k) × List PosT :=
  let z : Nat → Int := fun i => v.getD (o + i) 0
  let cells := cellsAll.filter fun s => z (6 * s.1.val + s.2.val) != 0
  if cells.isEmpty then ([], [])
  else ([⟨n, 0, [0, 1], fun τ => z (6 * (τ 0).val + (τ 1).val)⟩],
        cells.map fun s => ⟨0, [s.1, s.2], z (6 * s.1.val + s.2.val)⟩)

/-- A three-word cut: 57 integers `y_u[6], y_v[6], y_s[6], z₀, z[36], ω_u, ω_v` (paper §5.5). -/
def cut3 (a b c : Col) (v : Array Int) : Cut 1 :=
  let cp := cellPart (k := 1) 1 v 19
  let z0 := v.getD 18 0
  let wu := v.getD 55 0
  let wv := v.getD 56 0
  { margs := cp.1
    bals := [⟨1, 0, vec6 v 0⟩, ⟨1, 1, vec6 v 6⟩, ⟨1, 2, vec6 v 12⟩]
    poss := (if z0 == 0 then [] else [⟨1, [a, b, c], z0⟩]) ++ cp.2
    agrs := (if wu == 0 then [] else [⟨1, 0, 2, wu⟩]) ++ (if wv == 0 then [] else [⟨1, 1, 2, wv⟩])
    rows := [] }

/-- The scopes of the four-word cuts (`r45lib.SUBS4`), as word indices. -/
def subs4 : Nat → List (Wd 2)
  | 0 => [0, 1, 2]
  | 1 => [0, 1, 3]
  | 2 => [0, 2, 3]
  | 3 => [1, 2, 3]
  | _ => [0, 1, 2, 3]

/-- The pairs of the agreement multipliers of the four-word cuts (`r45lib.PAIRS4`). -/
def pairs4 : List (Wd 2 × Wd 2) := [(0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]

/-- The node of a scope. -/
def node4 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 3

/-- A four-word cut: `ui, y[6 |U|], z₀, z[36], ω[5]` (scope `U = subs4 ui`; paper §5.5). -/
def cut4 (a b c1 c2 : Col) (v : Array Int) : Cut 2 :=
  let ui := (v.getD 0 0).toNat
  let U := subs4 ui
  let n := node4 ui
  let o := 1 + 6 * U.length
  let z0 := v.getD o 0
  let cp := cellPart (k := 2) n v (o + 1)
  let req : List Col := if n == 1 then [a, b, c1] else if n == 2 then [a, b, c2] else [a, b, c1, c2]
  { margs := cp.1
    bals := U.zipIdx.map fun (w, i) => ⟨n, w, vec6 v (1 + 6 * i)⟩
    poss := (if z0 == 0 then [] else [⟨n, req, z0⟩]) ++ cp.2
    agrs := (pairs4.zipIdx).filterMap fun ((i, j), q) =>
      let w := v.getD (o + 37 + q) 0
      if w == 0 then none else some ⟨n, i, j, w⟩
    rows := [] }

/-! ### Reading the data -/

/-- The integers of a text (decimal, separated by spaces), line by line. -/
def parseIntRows (s : String) : Array (Array Int) := Id.run do
  let b := s.toUTF8
  let mut rows : Array (Array Int) := #[]
  let mut cur : Array Int := #[]
  let mut num : Nat := 0
  let mut neg := false
  let mut inNum := false
  for i in [0:b.size] do
    let x := b.get! i
    if x ≥ 48 && x ≤ 57 then
      num := num * 10 + (x.toNat - 48)
      inNum := true
    else if x == 45 then
      neg := true
    else
      if inNum then
        cur := cur.push (if neg then -(num : Int) else (num : Int))
      num := 0; neg := false; inNum := false
      if x == 10 then
        if !cur.isEmpty then rows := rows.push cur
        cur := #[]
  if inNum then cur := cur.push (if neg then -(num : Int) else (num : Int))
  if !cur.isEmpty then rows := rows.push cur
  return rows

/-- A cube given by two masks (bit `6a + b` for the cell `(a, b)`): the cells required present
and the cells required absent. -/
def cubeOfMasks (pos neg : Nat) : Cube :=
  (cellsAll.filter fun s => pos.testBit (6 * s.1.val + s.2.val),
   cellsAll.filter fun s => neg.testBit (6 * s.1.val + s.2.val))

/-- The mask pairs of a text with one line `pos neg` per cube. -/
def cubesOfText (s : String) : List (Nat × Nat) :=
  (parseIntRows s).toList.filterMap fun r =>
    match r.toList with
    | [p, n] => some (p.toNat, n.toNat)
    | _ => none

/-- The cubes of a list of mask pairs. -/
def cubesOf (l : List (Nat × Nat)) : List Cube := l.map fun p => cubeOfMasks p.1 p.2

/-! ### The checker -/

/-- The descriptors: those of `descsU true`, without the clauses of the rule of record when
`rule = false`. -/
def descsStd {k : Nat} (rule : Bool) (I : Inst k) (cc : List (List (Lit k))) : List (Desc k) :=
  if rule then descsU true I cc
  else (descsU true I cc).filter fun d =>
    match d with
    | .record _ _ => false
    | .sel _ _ _ _ _ => false
    | _ => true

/-- An instance with the support free and without hypotheses and mixed rows. -/
def instFree {k : Nat} (I : Inst k) : Bool :=
  decide (∀ a b : Col, (a, b) ∈ I.S) && I.pos.isEmpty && I.hyps.isEmpty && I.mrows.isEmpty

/-- **The checker of a batch of three-word standard instances**: the instance of the standard
cell `(a, b; c)`, the cuts of the pool (one line of 57 integers per cut), the cubes, coverage
depth 2, the LRAT proof in the compact encoding of `Erdos811/LratZ.lean`. -/
def checkStd3 (a b c : Col) (rule : Bool) (pool : String) (cubes : List (Nat × Nat))
    (lratz : String) : Bool :=
  let I := inst3 a b c
  instFree I && checkBatch I 2 (descsStd rule I) ((parseIntRows pool).toList.map (cut3 a b c ·))
    (cubesOf cubes) (LratZ.decodeLratZ lratz)

/-- **The checker of a batch of four-word standard instances** (standard cell `(a, b; c₁, c₂)`,
coverage depth 3). -/
def checkStd4 (a b c1 c2 : Col) (rule : Bool) (pool : String) (cubes : List (Nat × Nat))
    (lratz : String) : Bool :=
  let I := inst4 a b c1 c2
  instFree I && checkBatch I 3 (descsStd rule I) ((parseIntRows pool).toList.map (cut4 a b c1 c2 ·))
    (cubesOf cubes) (LratZ.decodeLratZ lratz)

/-! ### The clause sets in DIMACS form (for the solver; `StdMain.lean`) -/

/-- The clause set of an instance with cuts and a batch of cubes, numbered as `checkBatch`
numbers it, with the number of variables and the DIMACS numbers of the 36 cell variables
`Q 0 1 a b` (`0` if the variable does not occur).  Without cubes the batch clauses (whose first
clause would then be empty) are left out: that is the base clause set, for the search of cubes. -/
def dimacsOf {k : Nat} (I : Inst k) (rule : Bool) (cuts : List (Cut k)) (cubes : List Cube) :
    List (List Int) × Nat × List Nat × Nat :=
  let cc := (cuts.map (cutClause I)).filterMap id
  let nd := number (clauseSet I (descsStd rule I cc) cc)
  let qs := cellsAll.map fun s => match findVar nd.2 (Var.Q 0 1 s.1 s.2) with
    | some q => q + 1
    | none => 0
  (nd.1 ++ (if cubes.isEmpty then [] else cubeClauses nd.2 cubes), nd.2.size + cubes.length, qs,
    (cuts.map (cutClause I)).countP Option.isNone)

def dimacs3 (a b c : Col) (rule : Bool) (pool : String) (cubes : List (Nat × Nat)) :=
  dimacsOf (inst3 a b c) rule ((parseIntRows pool).toList.map (cut3 a b c ·)) (cubesOf cubes)

def dimacs4 (a b c1 c2 : Col) (rule : Bool) (pool : String) (cubes : List (Nat × Nat)) :=
  dimacsOf (inst4 a b c1 c2) rule ((parseIntRows pool).toList.map (cut4 a b c1 c2 ·)) (cubesOf cubes)

/-- `(inst3 a b c).legal 2` and `(inst4 a b c1 c2).legal 3`, for the tests. -/
def legal3 (a b c : Col) : Bool := (inst3 a b c).legal 2
def legal4 (a b c1 c2 : Col) : Bool := (inst4 a b c1 c2).legal 3

/-! ### Coverage tests on concrete data (their meaning: `Erdos811/Std/Sound.lean`) -/

/-- `img` matches the cube `(pos, neg)`: all bits of `pos` set, no bit of `neg` set. -/
def matchesMask (img : Nat) (p : Nat × Nat) : Bool := img &&& p.1 == p.1 && img &&& p.2 == 0

/-- The cube `p` is more general than the cube `(pos, neg)`: `p.1 ⊆ pos` and `p.2 ⊆ neg`. -/
def subCube (p : Nat × Nat) (pos neg : Nat) : Bool := pos &&& p.1 == p.1 && neg &&& p.2 == p.2

/-- Some cube of some batch matches `img`. -/
def coveredImg (bs : List (List (Nat × Nat))) (img : Nat) : Bool :=
  bs.any fun b => b.any (matchesMask img)

/-- Some cube of some batch is more general than `(pos, neg)`. -/
def coveredCube (bs : List (List (Nat × Nat))) (pos neg : Nat) : Bool :=
  bs.any fun b => b.any fun p => subCube p pos neg

end Erdos811.Std
