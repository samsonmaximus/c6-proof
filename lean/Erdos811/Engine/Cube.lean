/-
Reading a certificate of lane L-QC for universal instances (format of
`prover/lanes/LQC/cqverify.py`: fields `cuts`, `clauses`, `cubes`, `design`) and turning it into
an instance, a list of cuts and a list of cubes in the sense of `Erdos811/Engine/Defs.lean`.

The designs L1, RG, RGL, S, SP of paper §5.4 are not built into the engine.  The translation
below produces, from the nodes of the design that the file names (and the nodes that its cuts
use), an ordinary instance:

* a label `(a, b, c)` is a coverage word under the root on the cell `(a, b)` with colour `c`,
  *conditional on the type `[a, b]` of the root* (so no cell has to be present);
* the labels `(a, a, c)` of one colour `a` that occur in joins are chosen one after the other on
  one class (paper Remark 3.7);
* a join `(a; c1, c2)` is the node with the words `u, v, w_(a,a,c1), w_(a,a,c2)`;
* a key `(a, c; g; c3)` is a coverage word conditional on the type `(g, g, g)` of the label
  `(a, a, c)`, with its label-type node and its join-type node.

Nothing in this file is trusted or proved correct: `Engine.checkBatch` decides whether the
instance and the cuts that come out prove something.
-/
import Lean.Data.Json
import Erdos811.Engine.Cert

namespace Erdos811.Engine

open Lean (Json)

/-- Label-type nodes of the universal designs. -/
inductive UKey where
  | label (a b c : Nat)
  | cond (a c g c3 : Nat)
  deriving DecidableEq, Hashable, Repr

/-- Join-type nodes of the universal designs. -/
inductive UJKey where
  | join (a c1 c2 : Nat)
  | cjoin (a c g c3 : Nat)
  deriving DecidableEq, Hashable, Repr

structure ULabelCut where
  m : UKey
  alpha : Array Int
  y : Array Int
  z : Int
  wu : Int
  wv : Int

structure UJoinCut where
  j : UJKey
  a1 : Array Int
  a2 : Array Int
  z : Int
  w : Int

structure UCut where
  beta : Array Int
  gamma : Array Int
  zeta : List (Nat × Int)
  nodes : List ULabelCut
  joins : List UJoinCut

structure UCert where
  design : String
  cuts : Array UCut
  clauses : List (Nat × Array Nat × Bool)
  cubes : List (List Nat × List Nat)

/-! ### JSON -/

private def uArr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
private def uInts (j : Json) : Except String (Array Int) := do (← j.getArr?).mapM (·.getInt?)
private def uNats (j : Json) : Except String (List Nat) := do (← uArr j).mapM (·.getNat?)
private def uList (j : Json) (key : String) : Except String (List Json) :=
  match j.getObjVal? key with
  | .ok v => if v.isNull then return [] else uArr v
  | .error _ => return []

/-- A node name: `[a, b, c]`, or `["c", a, c, g, c3]`. -/
private def uKey (j : Json) : Except String (Bool × List Nat) := do
  match ← uArr j with
  | x :: rest =>
    match x.getStr? with
    | .ok _ => return (true, ← rest.mapM (·.getNat?))
    | .error _ => return (false, ← (x :: rest).mapM (·.getNat?))
  | [] => throw "empty node name"

def parseUCut (j : Json) : Except String UCut := do
  let nodes ← (← uList j "nodes").mapM fun e => do
    let m ← match ← uKey (← e.getObjVal? "m") with
      | (false, [a, b, c]) => pure (UKey.label a b c)
      | (true, [a, c, g, c3]) => pure (UKey.cond a c g c3)
      | _ => throw "bad label"
    return ({ m := m, alpha := ← uInts (← e.getObjVal? "alpha"), y := ← uInts (← e.getObjVal? "y"),
              z := ← (← e.getObjVal? "z").getInt?, wu := ← (← e.getObjVal? "wu").getInt?,
              wv := ← (← e.getObjVal? "wv").getInt? } : ULabelCut)
  let joins ← (← uList j "joins").mapM fun e => do
    let jk ← match ← uKey (← e.getObjVal? "j") with
      | (false, [a, c1, c2]) => pure (UJKey.join a c1 c2)
      | (true, [a, c, g, c3]) => pure (UJKey.cjoin a c g c3)
      | _ => throw "bad join"
    return ({ j := jk, a1 := ← uInts (← e.getObjVal? "a1"), a2 := ← uInts (← e.getObjVal? "a2"),
              z := ← (← e.getObjVal? "z").getInt?, w := ← (← e.getObjVal? "w").getInt? } : UJoinCut)
  let zeta ← (← uList j "zeta").mapM fun e => do
    match ← uArr e with
    | [s, v] => return (← s.getNat?, ← v.getInt?)
    | _ => throw "bad zeta"
  return { beta := ← uInts (← j.getObjVal? "beta"), gamma := ← uInts (← j.getObjVal? "gamma"),
           zeta := zeta, nodes := nodes, joins := joins }

def parseUCert (s : String) : Except String UCert := do
  let j ← Json.parse s
  let cuts ← (← uList j "cuts").mapM parseUCut
  let clauses ← (← uList j "clauses").mapM fun e => do
    match ← uArr e with
    | [k, pi, sw] => return (← k.getNat?, (← uNats pi).toArray, (← sw.getNat?) != 0)
    | _ => throw "bad clause descriptor"
  let cubes ← (← uList j "cubes").mapM fun e => do
    return (← uNats (← e.getObjVal? "pos"), ← uNats (← e.getObjVal? "neg"))
  let design := match j.getObjVal? "design" with
    | .ok v => (v.getStr?).toOption.getD "L1"
    | .error _ => "L1"
  return { design := design, cuts := cuts.toArray, clauses := clauses, cubes := cubes }

/-! ### Images of cuts (as in `cqverify.py`, `image`) -/

private def permArr (n : Nat) (f : Nat → Nat) (arr : Array Int) : Array Int := Id.run do
  let mut out : Array Int := Array.replicate n 0
  for t in List.range n do
    out := out.setIfInBounds (f t) (arr.getD t 0)
  return out

def uImage (c : UCut) (pi : Array Nat) (sw : Bool) : UCut :=
  let p (a : Nat) : Nat := pi.getD a 0
  let cimg (s : Nat) : Nat := if sw then 6 * p (s % 6) + p (s / 6) else 6 * p (s / 6) + p (s % 6)
  let timg (t : Nat) : Nat :=
    let x := t / 36
    let y := (t / 6) % 6
    let z := t % 6
    if sw then 36 * p y + 6 * p x + p z else 36 * p x + 6 * p y + p z
  { beta := permArr 6 p (if sw then c.gamma else c.beta)
    gamma := permArr 6 p (if sw then c.beta else c.gamma)
    zeta := c.zeta.map fun e => (cimg e.1, e.2)
    nodes := c.nodes.map fun e =>
      { m := (match e.m with
          | .label a b c' => if sw then .label (p b) (p a) (p c') else .label (p a) (p b) (p c')
          | .cond a c' g c3 => .cond (p a) (p c') (p g) (p c3))
        alpha := permArr 36 cimg e.alpha
        y := permArr 6 p e.y
        z := e.z
        wu := if sw then e.wv else e.wu
        wv := if sw then e.wu else e.wv }
    joins := c.joins.map fun e =>
      let b1 := permArr 216 timg e.a1
      let b2 := permArr 216 timg e.a2
      match e.j with
      | .cjoin a c' g c3 => { j := .cjoin (p a) (p c') (p g) (p c3), a1 := b1, a2 := b2, z := e.z, w := e.w }
      | .join a c1 c2 =>
        if p c1 > p c2 then { j := .join (p a) (p c2) (p c1), a1 := b2, a2 := b1, z := e.z, w := e.w }
        else { j := .join (p a) (p c1) (p c2), a1 := b1, a2 := b2, z := e.z, w := e.w } }

/-! ### From the certificate to an instance, cuts and cubes -/

structure ULoaded where
  L : Loaded
  cubes : List Cube

def convertU (R : UCert) : Except String ULoaded := do
  let cuts : List UCut := R.clauses.filterMap fun (i, pi, sw) =>
    (R.cuts[i]?).map fun c => uImage c pi sw
  if cuts.length != R.clauses.length then throw "clause descriptor out of range"
  -- The nodes: all nodes of the design named in the file (paper §5.4: L1: the 150 labels; RG:
  -- labels and the 60 joins; RGL, S, SP: labels, joins and the two nodes of every key of the key
  -- set), and in any case the nodes that the cuts use.  The base clauses of nodes that no cut
  -- uses are needed by the refutations (they restrict the variables of the labels).
  let all3 : List (Nat × Nat × Nat) :=
    (List.range 6).flatMap fun a => (List.range 6).flatMap fun b => (List.range 6).map fun c => (a, b, c)
  let all4 : List (Nat × Nat × Nat × Nat) :=
    (List.range 6).flatMap fun a => all3.map fun t => (a, t.1, t.2.1, t.2.2)
  let withJoins := R.design == "RG" || R.design == "RGL" || R.design == "S" || R.design == "SP"
  let isKey (t : Nat × Nat × Nat × Nat) : Bool :=
    let (a, c, g, c3) := t
    c != a && g != a && c3 != g &&
      (if R.design == "RGL" then g != c && c3 != a && c3 != c
       else if R.design == "S" then g == c
       else R.design == "SP")
  let mut labS : Std.HashSet (Nat × Nat × Nat) := {}
  let mut condS : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  let mut joinS : Std.HashSet (Nat × Nat × Nat) := {}
  let mut cjoinS : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  for (a, b, c) in all3 do
    if c != a && c != b then labS := labS.insert (a, b, c)
    if withJoins && a != b && a != c && b < c then joinS := joinS.insert (a, b, c)
  for t in all4 do
    if isKey t then
      condS := condS.insert t
      cjoinS := cjoinS.insert t
  for c in cuts do
    for e in c.nodes do
      match e.m with
      | .label a b c' => labS := labS.insert (a, b, c')
      | .cond a c' g c3 => condS := condS.insert (a, c', g, c3); labS := labS.insert (a, a, c')
    for e in c.joins do
      match e.j with
      | .join a c1 c2 =>
        joinS := joinS.insert (a, c1, c2)
        labS := (labS.insert (a, a, c1)).insert (a, a, c2)
      | .cjoin a c' g c3 =>
        cjoinS := cjoinS.insert (a, c', g, c3)
        condS := condS.insert (a, c', g, c3)
        labS := labS.insert (a, a, c')
  let labels := all3.filter labS.contains
  let joins := all3.filter joinS.contains
  let conds := all4.filter condS.contains
  let cjoins := all4.filter cjoinS.contains
  let nL := labels.length
  let k := nL + conds.length
  let labIdx (t : Nat × Nat × Nat) : Nat := labels.idxOf t
  let condIdx (t : Nat × Nat × Nat × Nat) : Nat := conds.idxOf t
  -- word indices and node indices
  let wLab (t : Nat × Nat × Nat) : Wd k := toWd k (labIdx t + 2)
  let wCond (t : Nat × Nat × Nat × Nat) : Wd k := toWd k (nL + condIdx t + 2)
  let nLab (t : Nat × Nat × Nat) : Nat := labIdx t + 1
  let nJoin (t : Nat × Nat × Nat) : Nat := nL + 1 + joins.idxOf t
  let nCond (t : Nat × Nat × Nat × Nat) : Nat := nL + 1 + joins.length + condIdx t
  let nCJoin (t : Nat × Nat × Nat × Nat) : Nat :=
    nL + 1 + joins.length + conds.length + cjoins.idxOf t
  -- the labels (a, a, c) that occur in a join are chosen on one class, in the order of c
  let chained (a : Nat) : List Nat :=
    (List.range 6).filter fun c => joins.any fun j => j.1 == a && (j.2.1 == c || j.2.2 == c)
  let mut defs : Array (WordDef k) := #[]
  for (a, b, c) in labels do
    let earlier := if a == b && (chained a).contains c then (chained a).filter (· < c) else []
    match earlier.getLast? with
    | some c' =>
      defs := defs.push
        { base := [(0, toCol a), (1, toCol a)] ++ earlier.map fun e => (wLab (a, a, e), toCol e)
          col := toCol c
          just := Just.marg (labIdx (a, a, c'))
          guard := [(0, [toCol a, toCol a])] }
    | none =>
      defs := defs.push
        { base := [(0, toCol a), (1, toCol b)]
          col := toCol c
          just := Just.trig 0 [toCol a, toCol b]
          guard := [(0, [toCol a, toCol b])] }
  for (a, c, g, c3) in conds do
    defs := defs.push
      { base := [(0, toCol g), (1, toCol g), (wLab (a, a, c), toCol g)]
        col := toCol c3
        just := Just.trig (nLab (a, a, c)) [toCol g, toCol g, toCol g]
        guard := [(nLab (a, a, c), [toCol g, toCol g, toCol g])] }
  let mut nodes : Array (NodeDef k) := #[{ ws := [0, 1], req := none, parents := [] }]
  for (a, b, c) in labels do
    nodes := nodes.push
      { ws := [0, 1, wLab (a, b, c)], req := some ([toCol a, toCol b, toCol c], labIdx (a, b, c)),
        parents := [0] }
  for (a, c1, c2) in joins do
    nodes := nodes.push
      { ws := [0, 1, wLab (a, a, c1), wLab (a, a, c2)]
        req := some ([toCol a, toCol a, toCol c1, toCol c2], labIdx (a, a, c2))
        parents := [nLab (a, a, c1), nLab (a, a, c2)] }
  for (a, c, g, c3) in conds do
    nodes := nodes.push
      { ws := [0, 1, wCond (a, c, g, c3)]
        req := some ([toCol g, toCol g, toCol c3], nL + condIdx (a, c, g, c3))
        parents := [0] }
  for (a, c, g, c3) in cjoins do
    nodes := nodes.push
      { ws := [0, 1, wLab (a, a, c), wCond (a, c, g, c3)]
        req := some ([toCol g, toCol g, toCol g, toCol c3], nL + condIdx (a, c, g, c3))
        parents := [nLab (a, a, c), nCond (a, c, g, c3)] }
  let cells : List (Col × Col) :=
    (List.finRange 6).flatMap fun a => (List.finRange 6).map fun b => (a, b)
  let I : Inst k :=
    { S := cells, pos := [], defs := defs, nodes := nodes, hyps := #[], mrows := #[] }
  let vec (v : Array Int) : Col → Int := fun a => v.getD a.val 0
  let conv (c : UCut) : Cut k :=
    let rootBal : List (BalT k) :=
      (if c.beta.all (· == 0) then [] else [⟨0, 0, vec c.beta⟩])
      ++ (if c.gamma.all (· == 0) then [] else [⟨0, 1, vec c.gamma⟩])
    let labInfo (m : UKey) : Nat × Wd k :=
      match m with
      | .label a b c' => (nLab (a, b, c'), wLab (a, b, c'))
      | .cond a c' g c3 => (nCond (a, c', g, c3), wCond (a, c', g, c3))
    let joinInfo (j : UJKey) : Nat × Nat × Nat × Wd k × Wd k :=
      match j with
      | .join a c1 c2 => (nJoin (a, c1, c2), nLab (a, a, c1), nLab (a, a, c2), wLab (a, a, c1),
          wLab (a, a, c2))
      | .cjoin a c' g c3 => (nCJoin (a, c', g, c3), nLab (a, a, c'), nCond (a, c', g, c3),
          wLab (a, a, c'), wCond (a, c', g, c3))
    let reqOf (n : Nat) : List Col := (((I.nodes[n]?).bind (·.req)).map (·.1)).getD []
    { margs :=
        (c.nodes.filterMap fun e =>
          if e.alpha.all (· == 0) then none else
            let al := e.alpha
            some ⟨(labInfo e.m).1, 0, [0, 1], fun τ => al.getD (6 * (τ 0).val + (τ 1).val) 0⟩)
        ++ c.joins.flatMap fun e =>
          let ji := joinInfo e.j
          let w1 : Wd k := ji.2.2.2.1
          let w2 : Wd k := ji.2.2.2.2
          let a1 := e.a1
          let a2 := e.a2
          [MargT.mk ji.1 ji.2.1 [0, 1, w1]
             (fun τ => a1.getD (36 * (τ 0).val + 6 * (τ 1).val + (τ w1).val) 0),
           MargT.mk ji.1 ji.2.2.1 [0, 1, w2]
             (fun τ => a2.getD (36 * (τ 0).val + 6 * (τ 1).val + (τ w2).val) 0)]
      bals := rootBal ++ c.nodes.filterMap fun e =>
        if e.y.all (· == 0) then none else some ⟨(labInfo e.m).1, (labInfo e.m).2, vec e.y⟩
      poss := (c.zeta.map fun e => ⟨0, [toCol (e.1 / 6), toCol (e.1 % 6)], e.2⟩)
        ++ (c.nodes.filterMap fun e =>
              if e.z == 0 then none else some ⟨(labInfo e.m).1, reqOf (labInfo e.m).1, e.z⟩)
        ++ c.joins.filterMap fun e =>
              if e.z == 0 then none else some ⟨(joinInfo e.j).1, reqOf (joinInfo e.j).1, e.z⟩
      agrs := (c.nodes.flatMap fun e =>
            (if e.wu == 0 then [] else [⟨(labInfo e.m).1, 0, (labInfo e.m).2, e.wu⟩])
            ++ (if e.wv == 0 then [] else [⟨(labInfo e.m).1, 1, (labInfo e.m).2, e.wv⟩]))
        ++ c.joins.filterMap fun e =>
            let ji := joinInfo e.j
            if e.w == 0 then none
            else some (AgrT.mk ji.1 ji.2.2.2.1 ji.2.2.2.2 e.w)
      rows := [] }
  let cell (s : Nat) : Col × Col := (toCol (s / 6), toCol (s % 6))
  return { L := { k := k, I := I, cuts := cuts.map conv }
           cubes := R.cubes.map fun cb => (cb.1.map cell, cb.2.map cell) }

def loadUCert (s : String) : Except String ULoaded := do convertU (← parseUCert s)

/-- The clause set of a loaded universal certificate with its batch of cubes, in DIMACS form,
with the number of variables (the selector variables of the cubes included). -/
def ULoaded.dimacs (U : ULoaded) : List (List Int) × Nat :=
  let cc := (U.L.cuts.map (cutClause U.L.I)).filterMap id
  let nd := number (clauseSet U.L.I (descsU true U.L.I cc) cc)
  (nd.1 ++ cubeClauses nd.2 U.cubes, nd.2.size + U.cubes.length)

/-- The checker for a certificate file of universal instances with a batch of cubes: the file is
read; the instance must leave the support free (every cell allowed, none required) and have no
hypotheses and no mixed rows; and `Engine.checkBatch` must accept it for coverage depth `d`, the
list `cubes` and the LRAT proof `lrat`. -/
def checkCubes (json lrat : String) (cubes : List Cube) (d : Nat) : Bool :=
  match loadUCert json with
  | .ok U =>
    decide (∀ a b : Col, (a, b) ∈ U.L.I.S) && U.L.I.pos.isEmpty && U.L.I.hyps.isEmpty
      && U.L.I.mrows.isEmpty && decide (U.cubes = cubes)
      && checkBatch U.L.I d (descsU true U.L.I) U.L.cuts cubes lrat
  | .error _ => false

end Erdos811.Engine
