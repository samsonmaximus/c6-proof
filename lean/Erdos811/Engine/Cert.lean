/-
Reading a certificate file of the lanes (format of `prover/lanes/LQD/DPROOF.md`: fields
`S, minagr, hyps, nodes, cuts, mrows, auts`) and turning it into an instance and a list of cuts
in the sense of `Erdos811/Engine/Defs.lean`.

Nothing in this file is trusted or proved correct: whatever instance and cuts come out, the
checker `Engine.check` decides whether they prove something, and the final theorem compares the
instance with the statement (`checkCert`).
-/
import Lean.Data.Json
import Erdos811.Engine.Defs

namespace Erdos811.Engine

open Lean (Json)

structure RawNode where
  ws : List Nat
  parents : List Nat
  req : Option (List Nat)
  trig : Option (Nat × List Nat)
  new : List Nat

structure RawNodeCut where
  id : Nat
  alpha : List (Nat × List (List Nat × Int))
  y : List (Nat × List Int)
  z : Int
  w : List ((Nat × Nat) × Int)

structure RawCut where
  sym : Bool
  beta : List Int
  gamma : List Int
  zeta : List ((Nat × Nat) × Int)
  eta : List (Nat × Int)
  theta : List (Nat × Int)
  nodes : List RawNodeCut

structure RawAut where
  pi : List Nat
  sw : Bool
  wm : List Nat
  nm : List Nat
  hm : List Nat
  rm : List Nat

structure RawCert where
  S : List (Nat × Nat)
  nodes : List RawNode
  hyps : List (List ((Nat × Nat) × Int) × Int)
  mrows : List (Nat × List (List Nat × Int) × List ((Nat × Nat) × Int))
  cuts : List RawCut
  auts : List RawAut

/-! ### JSON -/

private def jArr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
private def jNats (j : Json) : Except String (List Nat) := do (← jArr j).mapM (·.getNat?)
private def jInts (j : Json) : Except String (List Int) := do (← jArr j).mapM (·.getInt?)
private def jPair (j : Json) : Except String (Json × Json) := do
  match ← jArr j with
  | [a, b] => return (a, b)
  | _ => throw "pair expected"
private def jNatPair (j : Json) : Except String (Nat × Nat) := do
  let (a, b) ← jPair j
  return (← a.getNat?, ← b.getNat?)
private def jOpt (j : Json) (key : String) : Json := (j.getObjVal? key).toOption.getD Json.null
private def jList (j : Json) (key : String) : Except String (List Json) :=
  let v := jOpt j key
  if v.isNull then return [] else jArr v

def parseNode (j : Json) : Except String RawNode := do
  let req := jOpt j "req"
  let trig := jOpt j "trig"
  return {
    ws := ← jNats (← j.getObjVal? "words")
    parents := ← jNats (← j.getObjVal? "parents")
    req := ← (if req.isNull then pure none else do return some (← jNats req))
    trig := ← (if trig.isNull then pure none else do
      let (a, b) ← jPair trig
      return some (← a.getNat?, ← jNats b))
    new := ← (do (← jList j "new").mapM (·.getNat?)) }

def parseNodeCut (j : Json) : Except String RawNodeCut := do
  return {
    id := ← (← j.getObjVal? "id").getNat?
    alpha := ← (← jList j "alpha").mapM fun e => do
      let (p, lst) ← jPair e
      let l ← (← jArr lst).mapM fun x => do
        let (s, v) ← jPair x
        return (← jNats s, ← v.getInt?)
      return (← p.getNat?, l)
    y := ← (← jList j "y").mapM fun e => do
      let (w, vec) ← jPair e
      return (← w.getNat?, ← jInts vec)
    z := ← (← j.getObjVal? "z").getInt?
    w := ← (← jList j "w").mapM fun e => do
      let (p, v) ← jPair e
      return (← jNatPair p, ← v.getInt?) }

def parseCut (j : Json) : Except String RawCut := do
  let cellList (key : String) : Except String (List ((Nat × Nat) × Int)) := do
    (← jList j key).mapM fun e => do
      let (s, v) ← jPair e
      return (← jNatPair s, ← v.getInt?)
  let idxList (key : String) : Except String (List (Nat × Int)) := do
    (← jList j key).mapM fun e => do
      let (s, v) ← jPair e
      return (← s.getNat?, ← v.getInt?)
  return {
    sym := ((jOpt j "sym").getBool?).toOption.getD false
    beta := ← jInts (← j.getObjVal? "beta")
    gamma := ← jInts (← j.getObjVal? "gamma")
    zeta := ← cellList "zeta"
    eta := ← idxList "eta"
    theta := ← idxList "theta"
    nodes := ← (← jList j "nodes").mapM parseNodeCut }

def parseAut (j : Json) : Except String RawAut := do
  return {
    pi := ← jNats (← j.getObjVal? "pi")
    sw := (← (← j.getObjVal? "sw").getNat?) != 0
    wm := ← jNats (← j.getObjVal? "wm")
    nm := ← jNats (← j.getObjVal? "nm")
    hm := ← (do (← jList j "hm").mapM (·.getNat?))
    rm := ← (do (← jList j "rm").mapM (·.getNat?)) }

def parseCert (s : String) : Except String RawCert := do
  let j ← Json.parse s
  if ((jOpt j "minagr").getBool?).toOption != some true then throw "minagr must be true"
  if !(← jList j "ghyps").isEmpty || !(← jList j "gcl").isEmpty then throw "guarded facts"
  return {
    S := ← (← jList j "S").mapM jNatPair
    nodes := ← (← jList j "nodes").mapM parseNode
    hyps := ← (← jList j "hyps").mapM fun e => do
      let (co, ka) ← jPair e
      let l ← (← jArr co).mapM fun x => do
        let (s, v) ← jPair x
        return (← jNatPair s, ← v.getInt?)
      return (l, ← ka.getInt?)
    mrows := ← (← jList j "mrows").mapM fun e => do
      let tco ← (← jList e "tco").mapM fun x => do
        let (s, v) ← jPair x
        return (← jNats s, ← v.getInt?)
      let dco ← (← jList e "dco").mapM fun x => do
        let (s, v) ← jPair x
        return (← jNatPair s, ← v.getInt?)
      return (← (← e.getObjVal? "node").getNat?, tco, dco)
    cuts := ← (← jList j "cuts").mapM parseCut
    auts := ← (← jList j "auts").mapM parseAut }

/-! ### Images of cuts under the listed maps (as in `REF_29/r29_verify.py`, `image`) -/

private def lk {α : Type} [BEq α] {β : Type} (d : β) (l : List (α × β)) (x : α) : β :=
  ((l.find? (·.1 == x)).map (·.2)).getD d

def imageCut (nodes : List RawNode) (h : RawAut) (c : RawCut) : RawCut :=
  let pi (a : Nat) : Nat := h.pi.getD a 0
  let wm (x : Nat) : Nat := h.wm.getD x 0
  let nm (n : Nat) : Nat := h.nm.getD n 0
  let ws (n : Nat) : List Nat := ((nodes[n]?).map (·.ws)).getD []
  let cm (s : Nat × Nat) : Nat × Nat := if h.sw then (pi s.2, pi s.1) else (pi s.1, pi s.2)
  let permVec (v : List Int) : List Int :=
    let d := (List.range 6).map fun x => (pi x, v.getD x 0)
    (List.range 6).map fun y => lk 0 d y
  let timg (n : Nat) (tau : List Nat) : List Nat :=
    let d := (ws n).zip tau |>.map fun p => (wm p.1, pi p.2)
    (ws (nm n)).map fun x => lk 0 d x
  let b := if h.sw then c.gamma else c.beta
  let g := if h.sw then c.beta else c.gamma
  { sym := false
    beta := permVec b
    gamma := permVec g
    zeta := c.zeta.map fun e => (cm e.1, e.2)
    eta := c.eta.map fun e => (h.hm.getD e.1 0, e.2)
    theta := c.theta.map fun e => (h.rm.getD e.1 0, e.2)
    nodes := c.nodes.map fun e =>
      { id := nm e.id
        alpha := e.alpha.map fun a => (nm a.1, a.2.map fun x => (timg a.1 x.1, x.2))
        y := e.y.map fun a => (wm a.1, permVec a.2)
        z := e.z
        w := e.w.map fun a =>
          let i := wm a.1.1
          let j := wm a.1.2
          ((min i j, max i j), a.2) } }

/-! ### From the raw certificate to an instance and cuts -/

def toCol (c : Nat) : Col := if h : c < 6 then ⟨c, h⟩ else 0
def toWd (k x : Nat) : Wd k := if h : x < k + 2 then ⟨x, h⟩ else 0

/-- Coverage data of the raw nodes: `(node, new word, parent, σ, colour, conditional)`. -/
private def covData (nodes : List RawNode) : List (Nat × Nat × Nat × List Nat × Nat × Bool) :=
  (nodes.zipIdx).filterMap fun (nd, i) =>
    match nd.new, nd.parents, nd.req with
    | [x], [p], some req =>
      let rd := nd.ws.zip req
      let wp := ((nodes[p]?).map (·.ws)).getD []
      some (i, x, p, wp.map (lk 0 rd), lk 0 rd x, nd.trig.isSome)
    | _, _, _ => none

/-- Components of coverage words with the same parent and base type that are linked by a join
node with a requirement ("several words on one class"). -/
private def components (nodes : List RawNode)
    (cov : List (Nat × Nat × Nat × List Nat × Nat × Bool)) : List (Nat × Nat) :=
  let joins := nodes.filter fun nd => nd.new.isEmpty && nd.req.isSome
  let key (x : Nat) : Option (Nat × List Nat) :=
    (cov.find? (·.2.1 == x)).map fun e => (e.2.2.1, e.2.2.2.1)
  let links : List (Nat × Nat) := joins.flatMap fun nd =>
    nd.ws.flatMap fun x => nd.ws.filterMap fun y =>
      if x < y && (key x).isSome && key x == key y then some (x, y) else none
  let init : List (Nat × Nat) := cov.map fun e => (e.2.1, e.2.1)
  (List.range (cov.length + 1)).foldl (init := init) fun comp _ =>
    links.foldl (init := comp) fun comp (x, y) =>
      let m := min (lk 0 comp x) (lk 0 comp y)
      comp.map fun (w, cw) => if w == x || w == y then (w, m) else (w, cw)

structure Loaded where
  k : Nat
  I : Inst k
  cuts : List (Cut k)

def convertCut {k : Nat} (I : Inst k) (c : RawCut) : Cut k :=
  let vec (v : List Int) : Col → Int := fun a => v.getD a.val 0
  let rootBal : List (BalT k) :=
    (if c.beta.all (· == 0) then [] else [⟨0, 0, vec c.beta⟩])
    ++ (if c.gamma.all (· == 0) then [] else [⟨0, 1, vec c.gamma⟩])
  { margs := c.nodes.flatMap fun e => e.alpha.map fun a =>
      let wsP := I.W a.1
      let tbl : Std.HashMap (List Col) Int :=
        a.2.foldl (init := {}) fun m x => m.insert (x.1.map toCol) (m.getD (x.1.map toCol) 0 + x.2)
      ⟨e.id, a.1, wsP, fun τ => tbl.getD (wsP.map τ) 0⟩
    bals := rootBal ++ c.nodes.flatMap fun e => e.y.map fun a => ⟨e.id, toWd k a.1, vec a.2⟩
    poss := (c.zeta.map fun e => ⟨0, [toCol e.1.1, toCol e.1.2], e.2⟩)
      ++ c.nodes.filterMap fun e =>
        if e.z == 0 then none else
          match (I.nodes[e.id]?).bind (·.req) with
          | some (l, _) => some ⟨e.id, l, e.z⟩
          | none => some ⟨e.id, [], e.z⟩
    agrs := c.nodes.flatMap fun e => e.w.map fun a => ⟨e.id, toWd k a.1.1, toWd k a.1.2, a.2⟩
    rows := (c.eta.map fun e => ⟨false, e.1, e.2⟩) ++ (c.theta.map fun e => ⟨true, e.1, e.2⟩) }

def convert (R : RawCert) : Except String Loaded := do
  let nw := (R.nodes.flatMap (·.ws)).foldl max 0 + 1
  if nw < 2 then throw "no root"
  let k := nw - 2
  let cov := covData R.nodes
  let comp := components R.nodes cov
  -- justification word (number of the coverage word) of the requirement of a node
  let rj (n : Nat) : Nat :=
    match R.nodes[n]? with
    | some nd => (match nd.new with
        | [x] => x - 2
        | _ => nd.ws.foldl max 0 - 2)
    | none => 0
  let mut defs : Array (WordDef k) := #[]
  for j in List.range k do
    let x := j + 2
    match cov.find? (·.2.1 == x) with
    | none => throw s!"word {x} has no coverage node"
    | some (_, _, p, sig, c, cond) =>
      let wp := ((R.nodes[p]?).map (·.ws)).getD []
      let cx := lk 0 comp x
      let earlier := (cov.filter fun e => lk 0 comp e.2.1 == cx && e.2.1 < x).map fun e =>
        (e.2.1, e.2.2.2.2.1)
      let base : List (Wd k × Col) :=
        ((wp.zip sig).map fun q => (toWd k q.1, toCol q.2))
          ++ earlier.map fun q => (toWd k q.1, toCol q.2)
      let sigc := sig.map toCol
      let (just, guard) : Just × List (Nat × List Col) :=
        match earlier.getLast? with
        | some (x', _) => (Just.marg (x' - 2), ((defs[x' - 2]?).map (·.guard)).getD [])
        | none =>
          if cond then (Just.trig p sigc, [(p, sigc)])
          else if p == 0 then (Just.root, [])
          else (Just.marg (rj p), ((defs[rj p]?).map (·.guard)).getD [])
      defs := defs.push { base := base, col := toCol c, just := just, guard := guard }
  let nodes : Array (NodeDef k) := (R.nodes.zipIdx.map fun (nd, i) =>
    { ws := nd.ws.map (toWd k)
      req := nd.req.map fun l => (l.map toCol, rj i)
      parents := nd.parents }).toArray
  let I : Inst k :=
    { S := R.S.map fun s => (toCol s.1, toCol s.2)
      pos := R.S.map fun s => (toCol s.1, toCol s.2)
      defs := defs
      nodes := nodes
      hyps := (R.hyps.map fun h =>
        ({ entries := h.1.map fun e => (0, [toCol e.1.1, toCol e.1.2], e.2), kappa := h.2 } : Row)).toArray
      mrows := (R.mrows.map fun m =>
        ({ entries := (m.2.1.map fun e => (m.1, e.1.map toCol, e.2))
              ++ m.2.2.map fun e => (0, [toCol e.1.1, toCol e.1.2], -e.2),
           kappa := 0 } : Row)).toArray }
  let raw : List RawCut := R.cuts.flatMap fun c =>
    c :: (if c.sym then R.auts.map fun h => imageCut R.nodes h c else [])
  return { k := k, I := I, cuts := raw.map (convertCut I) }

def loadCert (s : String) : Except String Loaded := do convert (← parseCert s)

/-! ### Which clauses to generate -/

private def perms : List Col → List (List Col)
  | [] => [[]]
  | l => l.flatMap fun a => (perms (l.erase a)).map (a :: ·)
termination_by l => l.length
decreasing_by
  simp_wf
  rename_i h
  have := List.length_erase_of_mem h
  have : 0 < l.length := List.length_pos_of_mem h
  omega

/-- The descriptors of the base clauses and of the presence clauses needed by the given cut
clauses.  With `univ = true` (universal instances, paper §5.4) also: the clauses that identify
the cells of the table with the types of the root, the presence clauses for the pair `(u, v)`,
and the extension clauses (F1) from a node to the nodes it is a parent of. -/
def descsU {k : Nat} (univ : Bool) (I : Inst k) (cutCls : List (List (Lit k))) : List (Desc k) :=
    Id.run do
  let cols : List Col := List.finRange 6
  let mut ds : Array (Desc k) := #[]
  for a in cols do
    for b in cols do
      ds := ds.push (.root a b)
      if univ then ds := ds.push (.rootA a b)
  -- children of a node (nodes that list it as a parent)
  let mut children : Array (List Nat) := Array.replicate I.nodes.size []
  if univ then
    for n in List.range I.nodes.size do
      match I.nodes[n]? with
      | some nd =>
        for p in nd.parents do
          if p != 0 then children := children.modify p (n :: ·)
      | none => pure ()
  -- pairs and triples of words inside a node
  let mut pairs : Std.HashSet (Nat × Nat) := {}
  let mut triples : Std.HashSet (Nat × Nat × Nat) := {}
  let mut pairL : Array (Wd k × Wd k) := #[]
  let mut tripL : Array (Wd k × Wd k × Wd k) := #[]
  for nd in I.nodes do
    for i in nd.ws do
      for j in nd.ws do
        if i < j then
          if !(i.val == 0 && j.val == 1) && !pairs.contains (i.val, j.val) then
            pairs := pairs.insert (i.val, j.val)
            pairL := pairL.push (i, j)
          for l in nd.ws do
            if j < l && !triples.contains (i.val, j.val, l.val) then
              triples := triples.insert (i.val, j.val, l.val)
              tripL := tripL.push (i, j, l)
  let ps := perms cols
  for (i, j, l) in tripL do
    for p in ps do
      match p with
      | [a, b, c, d, e, f] => ds := ds.push (.rf i j l a b c d e f)
      | _ => pure ()
  for (i, j) in pairL do
    ds := ds.push (.record i j)
    for m in List.range 20 do
      for a in cols do
        for b in cols do
          if !inMask m a b then ds := ds.push (.sel i j m a b)
  let mut work : Array (Nat × List Col) := #[]
  for n in List.range I.nodes.size do
    match I.nodes[n]? with
    | some nd =>
      if nd.req.isSome then
        ds := ds.push (.req n)
        match reqClause I n with
        | some cl =>
          for lit in cl do
            match lit.2 with
            | .A m l => work := work.push (m, l)
            | _ => pure ()
        | none => pure ()
    | none => pure ()
  for cl in cutCls do
    for lit in cl do
      match lit.2 with
      | .A m l => work := work.push (m, l)
      | _ => pure ()
  -- presence clauses, closed under parents
  let mut seen : Std.HashSet (Nat × List Col) := {}
  let mut fuel := 0
  while fuel < work.size do
    let (n, l) := work[fuel]!
    fuel := fuel + 1
    if seen.contains (n, l) then continue
    seen := seen.insert (n, l)
    let z := (I.W n).zip l
    -- with `univ`: a pair of words that lies in a parent other than the root gets its presence
    -- clause from the parent
    let pws : List (List (Wd k)) :=
      if univ then (((I.nodes[n]?).map (·.parents)).getD []).filterMap fun p =>
        if p != 0 then some (I.W p) else none
      else []
    for (i, a) in z do
      for (j, b) in z do
        if i < j && (univ || !(i.val == 0 && j.val == 1))
            && !(pws.any fun ws => ws.contains i && ws.contains j) then
          ds := ds.push (.presQ n l i j a b)
    match I.nodes[n]? with
    | some nd =>
      for p in nd.parents do
        if p != 0 then
          let l' := (I.W p).map fun w => lk 0 z w
          ds := ds.push (.presA n l p l')
          work := work.push (p, l')
    | none => pure ()
    if univ && n != 0 then
      for p in children.getD n [] do
        ds := ds.push (.ext n l p)
        match extClause I n l p with
        | some cl =>
          for lit in cl do
            match lit.2 with
            | .A m l' => if lit.1 then work := work.push (m, l')
            | _ => pure ()
        | none => pure ()
  return ds.toList

/-- The descriptors for an instance with a fixed support. -/
def descs {k : Nat} (I : Inst k) (cutCls : List (List (Lit k))) : List (Desc k) :=
  descsU false I cutCls

/-- The clause set of a loaded certificate, in DIMACS form, with the number of variables. -/
def Loaded.dimacs (L : Loaded) : List (List Int) × Nat :=
  let cc := (L.cuts.map (cutClause L.I)).filterMap id
  let nd := number (clauseSet L.I (descs L.I cc) cc)
  (nd.1, nd.2.size)

end Erdos811.Engine

namespace Erdos811.Engine

/-- The checker for a certificate file without hypotheses and without mixed rows: the file is
read, its support must be the list `S`, and `Engine.check` must accept it for coverage depth `d`
with the LRAT proof `lrat` of the clause set that Lean computes. -/
def checkCert (json lrat : String) (S : List (Col × Col)) (d : Nat) : Bool :=
  match loadCert json with
  | .ok L =>
    decide (L.I.S = S) && decide (L.I.pos = S) && L.I.hyps.isEmpty && L.I.mrows.isEmpty
      && check L.I d (descs L.I) L.cuts lrat
  | .error _ => false

/-- The checker for a certificate file with hypotheses on the table and without mixed rows: as
`checkCert`, and the hypotheses of the file must be the list `H`. -/
def checkCertH (json lrat : String) (S : List (Col × Col)) (H : List TableHyp) (d : Nat) : Bool :=
  match loadCert json with
  | .ok L =>
    decide (L.I.S = S) && decide (L.I.pos = S) && decide (L.I.hyps.toList = H.map TableHyp.toRow) && L.I.mrows.isEmpty
      && check L.I d (descs L.I) L.cuts lrat
  | .error _ => false

/-- The checker for a certificate file with one coverage word under the root and one *zero row*
(the instances (C1), (C2) of the row dichotomy, paper §5.6): the word covers the cell `T` in
colour `c`, and the mixed row says that the type `(Z, r)` of `(u, v, w)` has mass `0`. -/
def checkCertZ (json lrat : String) (S : List (Col × Col)) (H : List TableHyp) (T : Col × Col)
    (c : Col) (Z : Col × Col) (r : Col) (d : Nat) : Bool :=
  match loadCert json with
  | .ok L =>
    decide (L.I.S = S) && decide (L.I.pos = S) && decide (L.I.hyps.toList = H.map TableHyp.toRow)
      && decide (L.I.defs.toList.map (fun w => (w.base, w.col)) = [([(0, T.1), (1, T.2)], c)])
      && decide (L.I.W 1 = [0, 1, wix L.k 0])
      && decide (L.I.mrows.toList = [⟨[(1, [Z.1, Z.2, r], -1)], 0⟩])
      && check L.I d (descs L.I) L.cuts lrat
  | .error _ => false

/-! ### Averaging certificates (paper §6.4; `prover/proofs/TOP_v2.md` Proposition A.8) -/

/-- The *averaging row* for a functional `g` on `[6]^3`, a scale `c > 0` and root coefficients
`e`, on node `1`:  `∑_{s ∈ S} e(s) D(s) - c ∑_{s ∈ S, a} g(s, a) μ_1(s, a) ≥ 0`. -/
def avgRow (S : List (Col × Col)) (g : Col → Col → Col → Int) (c : Int) (e : Col → Col → Int) :
    Row :=
  ⟨(S.flatMap fun s => (List.finRange 6).map fun a =>
        ((1 : Nat), [s.1, s.2, a], -(c * g s.1 s.2 a)))
      ++ S.map fun s => ((0 : Nat), [s.1, s.2], e s.1 s.2), 0⟩

/-- The instance with its mixed rows replaced by the single row `r`. -/
def Inst.withRow {k : Nat} (I : Inst k) (r : Row) : Inst k := { I with mrows := #[r] }

/-- The total coefficient of the type `l` of node `n` in a row. -/
def rowAt (r : Row) (n : Nat) (l : List Col) : Int :=
  (r.entries.filterMap fun en => if en.1 = n ∧ en.2.1 = l then some en.2.2 else none).sum

/-- The checker for one instance `I_a` of an *averaging certificate* (paper §6.4) with
`(σ, g, κ)`, `κ = kn / kd`.  The file must have: support `S` (a list without repetitions that
contains `σ`), hypotheses `H`; as its coverage word number `0` an ordinary coverage word under
the root, on the cell `σ` with colour `a`; node `1` with the words `u, v` and that word; exactly
one mixed row.

The mixed row.  Let `e(s)` be the coefficient of the cell `s` in the root part of the row of the
file.  The row that is given to `Engine.check` is not the row of the file but
`avgRow S g c e`, which Lean builds from `g`.  It is implied by
`G^g_(u,v)(w) ≤ Ḡ^g_(u,v) + κ λ` for tables with support `S`, because of the test with the
integers `R`, `C` (multipliers of the row sums and column sums of the table):
`6 e(s) - c ∑_a g(s, a) ≥ R(s_1) + C(s_2)` on `S` and `kd (∑ R + ∑ C) ≥ 6 c kn`.
In addition the row of the file is compared with `avgRow S g c e`: all its entries are cells at
the root or types `(s, a)`, `s ∈ S`, of node `1`, and the coefficient of `(s, a)` is `-c g(s, a)`
for all `s ∈ S` and all `a` (so the file's row and Lean's row are the same linear form). -/
def checkCertAvg (json lrat : String) (S : List (Col × Col)) (H : List TableHyp) (σ : Col × Col)
    (a : Col) (g : Col → Col → Col → Int) (kn kd c : Int) (R C : List Int) (d : Nat) : Bool :=
  match loadCert json with
  | .ok L =>
    match L.I.mrows.toList with
    | [r] =>
      let e := fun x y => rowAt r 0 [x, y]
      let I' := L.I.withRow (avgRow S g c e)
      decide (L.I.S = S) && decide (L.I.pos = S) && decide S.Nodup && S.contains σ
        && decide (L.I.hyps.toList = H.map TableHyp.toRow)
        && decide ((L.I.defs[0]?).map (fun w => (w.base, w.col)) = some ([(0, σ.1), (1, σ.2)], a))
        && decide (L.I.W 1 = [0, 1, wix L.k 0])
        && r.entries.all (fun en =>
              (en.1 == 0 && en.2.1.length == 2)
              || (en.1 == 1 && (match en.2.1 with
                                | [x, y, _] => S.contains (x, y)
                                | _ => false)))
        && S.all (fun s => (List.finRange 6).all fun x =>
              rowAt r 1 [s.1, s.2, x] == -(c * g s.1 s.2 x))
        && decide (0 < c) && decide (0 < kd) && decide (0 < kn)
        && S.all (fun s => decide (R.getD s.1.val 0 + C.getD s.2.val 0
              ≤ 6 * e s.1 s.2 - c * sum6 (g s.1 s.2)))
        && decide (6 * c * kn ≤ kd * sum6 (fun i => R.getD i.val 0 + C.getD i.val 0))
        && check I' d (descs I') L.cuts lrat
    | _ => false
  | .error _ => false

end Erdos811.Engine
