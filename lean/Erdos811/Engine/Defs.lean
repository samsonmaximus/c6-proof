/-
The certificate engine, computable part: instances, cuts, the clause set and the checker.

This file imports no Mathlib.  Everything here is a program; what it means is in
`Erdos811/Engine/Sound.lean`.  The design rule: a clause is only ever produced by a small builder
that tests locally what the soundness proof of that clause needs.  How the builders are called
(which triples, which types, in which order) is irrelevant for soundness.

Sources: `paper/rainbow_c6.tex` §5 (Section "Certificates"), `prover/lanes/LQD/DPROOF.md` §1–3,
`prover/lanes/LBR/BRIDGE.md` §3.
-/
import Std
import Erdos811.Lrat
import Erdos811.Masks

namespace Erdos811.Engine

/-- Colours. -/
abbrev Col := Fin 6
/-- Word indices of an instance with `k` coverage words: `0 = u`, `1 = v`, then `2, …, k+1`. -/
abbrev Wd (k : Nat) := Fin (k + 2)
/-- Types, as functions on all word indices.  A type of a node with word list `ws` is a function
that is `0` outside `ws`. -/
abbrev Ty (k : Nat) := Wd k → Col

/-- Restriction of a type to a word list. -/
def res {k : Nat} (ws : List (Wd k)) (τ : Ty k) : Ty k := fun w => if w ∈ ws then τ w else 0

/-- The type of the node with word list `ws` given by the list `l` of colours (aligned with
`ws`). -/
def ofList {k : Nat} (ws : List (Wd k)) (l : List Col) : Ty k := fun w => l.getD (ws.idxOf w) 0

/-- How the presence of the base type of a coverage word is known. -/
inductive Just where
  /-- the base is a cell of `S` at the root -/
  | root
  /-- the base is a marginal of the coverage type of the earlier coverage word number `y` -/
  | marg (y : Nat)
  /-- the base is a marginal of the type `l` of node `n`; the word is conditional on `A n l` -/
  | trig (n : Nat) (l : List Col)

/-- The definition of the coverage word number `j` (word index `j + 2`): it is chosen, by
covering, to have colour `col` on a positive part of the class `base`, when that class has
positive mass.  `base` lists earlier words with their colours.  `guard` lists the literals
`A n l` under which the class `base` is known to have positive mass. -/
structure WordDef (k : Nat) where
  base : List (Wd k × Col)
  col : Col
  just : Just
  guard : List (Nat × List Col)

/-- A node: its word list (starting with `0, 1`), an optional requirement type together with the
number of the coverage word whose coverage type contains it, and its parents (used only to
generate presence clauses). -/
structure NodeDef (k : Nat) where
  ws : List (Wd k)
  req : Option (List Col × Nat)
  parents : List Nat

/-- A linear row `∑ c · μ_n(l) ≥ κ · λ` in the masses of types `(n, l)`.  Used for hypotheses on
the table (all entries at the root) and for mixed rows. -/
structure Row where
  entries : List (Nat × List Col × Int)
  kappa : Int
  deriving DecidableEq

/-- A linear hypothesis on the table of the pair of record, `∑ c · D(a, b) ≥ κ · λ`, as it
appears in the statement of a theorem: the list of `((a, b), c)` and `κ`. -/
abbrev TableHyp := List ((Col × Col) × Int) × Int

/-- The row of a hypothesis on the table: all its entries are at the root. -/
def TableHyp.toRow (h : TableHyp) : Row :=
  ⟨h.1.map fun e => (0, [e.1.1, e.1.2], e.2), h.2⟩

/-- An instance.  The support of the table of `(u, v)` is described by two lists of cells: it is
contained in `S` and contains `pos`.  For an instance with a fixed support `pos = S`; for a
*universal instance under a cube* (paper §5.4) `pos` are the cells required present and `S` is
the complement of the cells required absent. -/
structure Inst (k : Nat) where
  S : List (Col × Col)
  pos : List (Col × Col)
  defs : Array (WordDef k)
  nodes : Array (NodeDef k)
  /-- hypotheses on the table: part of the statement proved -/
  hyps : Array Row
  /-- mixed rows: the statement proved is that one of them fails -/
  mrows : Array Row

variable {k : Nat}

/-- The word index of the coverage word number `j`. -/
def wix (k j : Nat) : Wd k := if h : j + 2 < k + 2 then ⟨j + 2, h⟩ else 0

/-- Word list of node `n` (empty if there is no such node). -/
def Inst.W (I : Inst k) (n : Nat) : List (Wd k) := (I.nodes[n]?.map (·.ws)).getD []

/-- The coverage type of the coverage word number `j`. -/
def WordDef.cov (d : WordDef k) (j : Nat) : List (Wd k × Col) := d.base ++ [(wix k j, d.col)]

/-! ### Propositional variables and literals -/

/-- The variables of the encoding (paper §5.3): `Q i j a b` = "the cell `(a,b)` of the table of
the words `i, j` is present"; `G i j` = "`agr(i,j) ≥ agr(u,v)`"; `sel i j m` = "the support of the
table of `i, j` lies in mask `m`"; `A n l` = "the type `l` is present at node `n`". -/
inductive Var (k : Nat) where
  | Q (i j : Wd k) (a b : Col)
  | G (i j : Wd k)
  | sel (i j : Wd k) (m : Nat)
  | A (n : Nat) (l : List Col)
  deriving DecidableEq, Hashable, Repr

/-- A literal: `(true, x)` is `x`, `(false, x)` is `¬x`. -/
abbrev Lit (k : Nat) := Bool × Var k

/-! ### Base clauses -/

/-- All lists of colours of length `m`. -/
def allLists : Nat → List (List Col)
  | 0 => [[]]
  | m + 1 => (allLists m).flatMap fun l => (List.finRange 6).map (· :: l)

/-- Unit clauses for the table of `(u, v)`: a cell outside `S` is absent, a cell of `pos` is
present (the literals of the cube; for a fixed support these fix all 36 cells). -/
def rootClause (I : Inst k) (a b : Col) : Option (List (Lit k)) :=
  if (a, b) ∈ I.S then (if (a, b) ∈ I.pos then some [(true, Var.Q 0 1 a b)] else none)
  else some [(false, Var.Q 0 1 a b)]

/-- The cell `(a, b)` of the table of `(u, v)` is the type `[a, b]` of the root: `Q 0 1 a b`
implies `A 0 [a, b]` (the converse is a presence clause). -/
def rootAClause (a b : Col) : List (Lit k) :=
  [(false, Var.Q 0 1 a b), (true, Var.A 0 [a, b])]

/-- No rainbow hexagon on the words `i, j, l` (paper (F5), clause family (1)). -/
def rfClause (i j l : Wd k) (a b c d e f : Col) : Option (List (Lit k)) :=
  if [a, b, c, d, e, f].Nodup then
    some [(false, Var.Q i l a f), (false, Var.Q i j b c), (false, Var.Q j l d e)]
  else none

/-- Rule of record for the pair `i, j` (paper (F4), clause family (2)). -/
def recClause (i j : Wd k) : List (Lit k) :=
  (true, Var.G i j) :: (List.range 20).map fun m => (true, Var.sel i j m)

/-- A mask excludes the cells outside it. -/
def selClause (i j : Wd k) (m : Nat) (a b : Col) : Option (List (Lit k)) :=
  if inMask m a b then none else some [(false, Var.sel i j m), (false, Var.Q i j a b)]

/-- Presence of a type implies presence of the cell of two of its words (clause family (3)). -/
def presQClause (I : Inst k) (n : Nat) (l : List Col) (i j : Wd k) (a b : Col) :
    Option (List (Lit k)) :=
  let z := (I.W n).zip l
  if z.contains (i, a) && z.contains (j, b) then
    some [(false, Var.A n l), (true, Var.Q i j a b)]
  else none

/-- Presence of a type implies presence of its marginal at another node. -/
def presAClause (I : Inst k) (n : Nat) (l : List Col) (p : Nat) (l' : List Col) :
    Option (List (Lit k)) :=
  let z := (I.W n).zip l
  if ((I.W p).zip l').all z.contains then
    some [(false, Var.A n l), (true, Var.A p l')]
  else none

/-- The guard literals of the requirement of node `n`, negated. -/
def reqGuard (I : Inst k) (n : Nat) : List (Lit k) :=
  match I.nodes[n]? with
  | some nd =>
    match nd.req with
    | some (_, y) =>
      match I.defs[y]? with
      | some d => d.guard.map fun g => (false, Var.A g.1 g.2)
      | none => []
    | none => []
  | none => []

/-- All colour lists for the word list `ws` whose colour at `w` is taken from `cand w`. -/
def extLists (cand : Wd k → List Col) : List (Wd k) → List (List Col)
  | [] => [[]]
  | w :: ws => (cand w).flatMap fun c => (extLists cand ws).map (c :: ·)

/-- A present type of node `n` extends to a present type of node `p`, if all words of `n` are
words of `p` (fact (F1): a positive marginal has a positive summand; paper §5.4, the last two
clauses of a join-type node).  The literals `A p l'` are those of the colour lists `l'` that
agree with `l` on the words of `n`. -/
def extClause (I : Inst k) (n : Nat) (l : List Col) (p : Nat) : Option (List (Lit k)) :=
  if (I.W n).all (I.W p).contains then
    let z := (I.W n).zip l
    some ((false, Var.A n l) ::
      (extLists (fun w => (List.finRange 6).filter fun c => z.all fun q => q.1 != w || q.2 == c)
        (I.W p)).map fun l' => (true, Var.A p l'))
  else none

/-- The requirement of node `n` (clause family (4)), guarded. -/
def reqClause (I : Inst k) (n : Nat) : Option (List (Lit k)) :=
  match I.nodes[n]? with
  | some nd =>
    match nd.req with
    | some (l, y) =>
      match I.defs[y]? with
      | some d =>
        if (nd.ws.zip l).all (d.cov y).contains then
          some ((true, Var.A n l) :: reqGuard I n)
        else none
      | none => none
    | none => none
  | none => none

/-! ### Cuts -/

/-- Multiplier of a marginal relation (F1): link from node `n` to node `P` with word list `wsP`;
`f` is the function `α_{n,P}`. -/
structure MargT (k : Nat) where
  n : Nat
  P : Nat
  wsP : List (Wd k)
  f : Ty k → Int

/-- Multiplier of a balance relation (F2): node `n`, word `w`, `f = y_{n,w}` (or `β`, `γ`). -/
structure BalT (k : Nat) where
  n : Nat
  w : Wd k
  f : Col → Int

/-- Multiplier `a ≥ 0` of the positivity of the type `l` at node `n` (F3): `ζ` or `z`. -/
structure PosT where
  n : Nat
  l : List Col
  a : Int

/-- Multiplier `a ≥ 0` of the agreement inequality of the words `i, j` at node `n` (F4): `ω`. -/
structure AgrT (k : Nat) where
  n : Nat
  i : Wd k
  j : Wd k
  a : Int

/-- Multiplier `a ≥ 0` of a row (`mixed = false`: hypothesis number `r`, `η`; `mixed = true`:
mixed row number `r`, `θ`). -/
structure RowT where
  mixed : Bool
  r : Nat
  a : Int

/-- A cut: its multipliers. -/
structure Cut (k : Nat) where
  margs : List (MargT k)
  bals : List (BalT k)
  poss : List PosT
  agrs : List (AgrT k)
  rows : List RowT

/-- The row a `RowT` refers to. -/
def Inst.row (I : Inst k) (t : RowT) : Row :=
  ((if t.mixed then I.mrows[t.r]? else I.hyps[t.r]?)).getD ⟨[], 0⟩

/-- Coefficient of the point `(n, l)` in the function `g`: `c` at the type `l` of node `n`. -/
def ptCoef (I : Inst k) (n : Nat) (l : List Col) (c : Int) (m : Nat) (τ : Ty k) : Int :=
  if m = n ∧ (I.W n).map τ = l then c else 0

/-- Coefficient of a marginal multiplier: `+f(τ|P)` at the child, `-f(τ)` at the parent. -/
def MargT.coef (t : MargT k) (m : Nat) (τ : Ty k) : Int :=
  (if m = t.n then t.f (res t.wsP τ) else 0) - (if m = t.P then t.f τ else 0)

/-- Coefficient of a balance multiplier: `f(τ_w)` at the node. -/
def BalT.coef (t : BalT k) (m : Nat) (τ : Ty k) : Int :=
  if m = t.n then t.f (τ t.w) else 0

/-- Coefficient of an agreement multiplier: `a ([τ_i = τ_j] - [τ_u = τ_v])` at the node. -/
def AgrT.coef (t : AgrT k) (m : Nat) (τ : Ty k) : Int :=
  if m = t.n then t.a * ((if τ t.i = τ t.j then 1 else 0) - (if τ 0 = τ 1 then 1 else 0)) else 0

/-- Coefficient of a row multiplier: `a` times the entries of the row. -/
def rowCoef (I : Inst k) (t : RowT) (m : Nat) (τ : Ty k) : Int :=
  ((I.row t).entries.map fun e => ptCoef I e.1 e.2.1 (t.a * e.2.2) m τ).sum

/-- The function `g_m(τ)` of the cut rule (paper Lemma 5.2), as a sum over the multipliers. -/
def Cut.g (I : Inst k) (c : Cut k) (m : Nat) (τ : Ty k) : Int :=
  (c.margs.map fun t => t.coef m τ).sum
  + (c.bals.map fun t => t.coef m τ).sum
  + (c.poss.map fun t => ptCoef I t.n t.l t.a m τ).sum
  + (c.agrs.map fun t => t.coef m τ).sum
  + (c.rows.map fun t => rowCoef I t m τ).sum

/-- `∑_c f c`. -/
def sum6 (f : Col → Int) : Int := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- The constant `c_λ` of the cut. -/
def Cut.clam (I : Inst k) (c : Cut k) : Int :=
  (c.bals.map fun t => sum6 t.f).sum + (c.rows.map fun t => t.a * (I.row t).kappa).sum

/-- The constant `Z` of the cut. -/
def Cut.Z (c : Cut k) : Int := (c.poss.map (·.a)).sum

/-- The lists of colours for the types of a node with `len` words whose first two colours form
a cell of `S` (for `len = 2`: the cells of `S`). -/
def Inst.types (I : Inst k) (len : Nat) : List (List Col) :=
  I.S.flatMap fun s => (allLists (len - 2)).map fun l => s.1 :: s.2 :: l

/-- The nodes a cut touches. -/
def Cut.touched (I : Inst k) (c : Cut k) : List Nat :=
  c.margs.flatMap (fun t => [t.n, t.P]) ++ c.bals.map (·.n) ++ c.poss.map (·.n)
    ++ c.agrs.map (·.n) ++ c.rows.flatMap (fun t => (I.row t).entries.map (·.1))

/-- Condition on a positivity multiplier: at the root none (the cell is guarded, see
`rootGuard`); at another node the type must be the requirement type of the node (then it is
present under the guard of the requirement). -/
def posCond (I : Inst k) (t : PosT) : Bool :=
  if t.n = 0 then true
  else
    match I.nodes[t.n]? with
    | some nd =>
      match nd.req with
      | some (l, _) => decide (l = t.l) && (reqClause I t.n).isSome
      | none => false
    | none => false

/-- The guard of a positivity multiplier on the type `l` of the root: nothing if `l` is a cell of
`pos`, otherwise the literal `¬A 0 l` (paper §5.4: `⋁_{ζ_s > 0} ¬s(s)`). -/
def rootGuard (I : Inst k) (l : List Col) : List (Lit k) :=
  if (match l with
      | [a, b] => I.pos.contains (a, b)
      | _ => false) then [] else [(false, Var.A 0 l)]

/-- The guard literals of a positivity multiplier. -/
def posGuard (I : Inst k) (t : PosT) : List (Lit k) :=
  if t.n = 0 then rootGuard I t.l else reqGuard I t.n

/-- Legality of the multipliers of a cut. -/
def Cut.legal (I : Inst k) (c : Cut k) : Bool :=
  c.margs.all (fun t => decide (t.n < I.nodes.size) && decide (t.P < I.nodes.size)
      && decide (I.W t.P = t.wsP) && t.wsP.all (fun w => (I.W t.n).contains w))
  && c.bals.all (fun t => decide (t.n < I.nodes.size) && (I.W t.n).contains t.w)
  && c.poss.all (fun t => decide (t.n < I.nodes.size) && decide (0 ≤ t.a)
      && decide (t.l.length = (I.W t.n).length) && posCond I t)
  && c.agrs.all (fun t => decide (t.n < I.nodes.size) && decide (0 ≤ t.a)
      && (I.W t.n).contains t.i && (I.W t.n).contains t.j)
  && c.rows.all (fun t => decide (0 ≤ t.a)
      && (I.row t).entries.all (fun e => decide (e.1 < I.nodes.size)
            && decide (e.2.1.length = (I.W e.1).length)))

/-- The clause of a cut (clause family (5); with the support free: paper §5.4), or `none` if a
side condition fails.  There is no condition on `g` at the root: the cells `s` of `S` with
`g_0(s) > 0` give the literals `A 0 s`. -/
def cutClause (I : Inst k) (c : Cut k) : Option (List (Lit k)) :=
  if c.legal I
      && decide (0 ≤ c.clam I) && (decide (0 < c.Z) || decide (0 < c.clam I)) then
    let ns := (List.range I.nodes.size).filter fun n => (c.touched I).contains n
    some (
      (ns.flatMap fun n =>
        (I.types (I.W n).length).filterMap fun l =>
          if 0 < c.g I n (ofList (I.W n) l) then some (true, Var.A n l) else none)
      ++ (c.agrs.filterMap fun t => if 0 < t.a then some (false, Var.G t.i t.j) else none)
      ++ (c.poss.flatMap fun t => if 0 < t.a then posGuard I t else []))
  else none

/-! ### Legality of an instance -/

/-- Legality of the coverage word number `j` for coverage depth `d`. -/
def WordDef.legal (I : Inst k) (d : Nat) (j : Nat) (wd : WordDef k) : Bool :=
  decide (wd.base.length ≤ d) && wd.base.all (fun p => decide (p.1.val < j + 2))
  && (match wd.just with
      | .root =>
        match wd.base with
        | [(x, a), (y, b)] => decide (x = 0) && decide (y = 1) && I.pos.contains (a, b)
        | _ => false
      | .marg y =>
        decide (y < j) &&
        (match I.defs[y]? with
         | some d' => wd.base.all (d'.cov y).contains && d'.guard.all wd.guard.contains
         | none => false)
      | .trig n l => wd.base.all ((I.W n).zip l).contains && wd.guard.contains (n, l))

/-- Legality of an instance for coverage depth `d`: every coverage word is legal, there are at
most `k` of them, node `0` is the root, every word list starts with `0, 1`. -/
def Inst.legal (I : Inst k) (d : Nat) : Bool :=
  decide (I.defs.size ≤ k)
  && (List.range I.defs.size).all (fun j =>
        match I.defs[j]? with
        | some wd => wd.legal I d j
        | none => false)
  && decide (I.W 0 = [0, 1])
  && (List.range I.nodes.size).all (fun n =>
        match I.W n with
        | x :: y :: _ => decide (x = 0) && decide (y = 1)
        | _ => false)

/-! ### The clause set

`descs` is an arbitrary enumeration of clause descriptors; `build` turns a descriptor into a
clause, or into nothing if the local test of its builder fails.  The clause set of an instance
with cuts is `(descs.filterMap build) ++ (the clauses of the cuts)`. -/

/-- Descriptors of the clauses that do not come from cuts. -/
inductive Desc (k : Nat) where
  | root (a b : Col)
  | rootA (a b : Col)
  | ext (n : Nat) (l : List Col) (p : Nat)
  | rf (i j l : Wd k) (a b c d e f : Col)
  | record (i j : Wd k)
  | sel (i j : Wd k) (m : Nat) (a b : Col)
  | presQ (n : Nat) (l : List Col) (i j : Wd k) (a b : Col)
  | presA (n : Nat) (l : List Col) (p : Nat) (l' : List Col)
  | req (n : Nat)

/-- The clause of a descriptor. -/
def build (I : Inst k) : Desc k → Option (List (Lit k))
  | .root a b => rootClause I a b
  | .rootA a b => some (rootAClause a b)
  | .ext n l p => extClause I n l p
  | .rf i j l a b c d e f => rfClause i j l a b c d e f
  | .record i j => some (recClause i j)
  | .sel i j m a b => selClause i j m a b
  | .presQ n l i j a b => presQClause I n l i j a b
  | .presA n l p l' => presAClause I n l p l'
  | .req n => reqClause I n

/-- The clause set (paper §5.3), given the list of descriptors to use and the clauses of the
cuts. -/
def clauseSet (I : Inst k) (ds : List (Desc k)) (cutCls : List (List (Lit k))) :
    List (List (Lit k)) :=
  ds.filterMap (build I) ++ cutCls

/-! ### Numbering of the variables -/

/-- `dim` is the DIMACS form of `cls` for the numbering whose inverse is `names`: literal by
literal, `names[|i| - 1]` is the variable and the sign of `i` is the sign of the literal. -/
def checkNum (cls : List (List (Lit k))) (dim : List (List Int)) (names : Array (Var k)) : Bool :=
  decide (cls.length = dim.length) &&
  (cls.zip dim).all fun cd =>
    decide (cd.1.length = cd.2.length) &&
    (cd.1.zip cd.2).all fun li =>
      decide (names[li.2.natAbs - 1]? = some li.1.2) && (decide (0 < li.2) == li.1.1)
        && decide (li.2 ≠ 0)

/-- Number the variables in order of first occurrence. -/
def number (cls : List (List (Lit k))) : List (List Int) × Array (Var k) :=
  let step (st : Std.HashMap (Var k) Nat × Array (Var k)) (x : Var k) :
      (Std.HashMap (Var k) Nat × Array (Var k)) × Nat :=
    match st.1[x]? with
    | some n => (st, n)
    | none => ((st.1.insert x (st.2.size + 1), st.2.push x), st.2.size + 1)
  let (st, out) := cls.foldl (init := ((({} : Std.HashMap (Var k) Nat), (#[] : Array (Var k))),
      (#[] : Array (List Int)))) fun (st, out) c =>
    let (st, d) := c.foldl (init := (st, (#[] : Array Int))) fun (st, d) lit =>
      let (st, n) := step st lit.2
      (st, d.push (if lit.1 then (n : Int) else -(n : Int)))
    (st, out.push d.toList)
  (out.toList, st.2)

/-- The checker for an instance with cuts: legality of the instance for coverage depth `d`, all
cuts pass their side conditions, and the LRAT proof refutes the clause set. -/
def check (I : Inst k) (d : Nat) (ds : List (List (Lit k)) → List (Desc k)) (cuts : List (Cut k))
    (lrat : String) : Bool :=
  let cc := cuts.map (cutClause I)
  let cls := clauseSet I (ds (cc.filterMap id)) (cc.filterMap id)
  let nd := number cls
  I.legal d && cc.all Option.isSome && checkNum cls nd.1 nd.2
    && Std.Tactic.BVDecide.Reflect.verifyCert (cnfOfDimacs nd.1) lrat

/-! ### Batches of cubes (paper §5.4, "Batches and classes") -/

/-- A cube: the cells required present and the cells required absent. -/
abbrev Cube := List (Col × Col) × List (Col × Col)

/-- The position of the variable `x` in the numbering, if it occurs. -/
def findVar (names : Array (Var k)) (x : Var k) : Option Nat :=
  let i := names.toList.idxOf x
  if names[i]? = some x then some i else none

/-- The clause `¬t_i ∨ ℓ` for the literal `ℓ` of the cell `s` (`sign = true`: present) of cube
number `i`, in DIMACS form: `t_i` is the variable `nv + 1 + i` behind the `nv` numbered
variables, the cell is the variable `Q 0 1 s.1 s.2`.  No clause if that variable does not
occur. -/
def cubeLit (names : Array (Var k)) (i : Nat) (sign : Bool) (s : Col × Col) : Option (List Int) :=
  match findVar names (Var.Q 0 1 s.1 s.2) with
  | some q =>
    some [-((names.size + 1 + i : Nat) : Int),
      if sign then ((q + 1 : Nat) : Int) else -((q + 1 : Nat) : Int)]
  | none => none

/-- The clauses of a batch of cubes: `t_0 ∨ … ∨ t_{B-1}` and `¬t_i ∨ ℓ` for every literal `ℓ` of
cube `i`. -/
def cubeClauses (names : Array (Var k)) (cubes : List Cube) : List (List Int) :=
  ((List.range cubes.length).map fun i => ((names.size + 1 + i : Nat) : Int))
    :: cubes.zipIdx.flatMap fun ci =>
        ci.1.1.filterMap (cubeLit names ci.2 true) ++ ci.1.2.filterMap (cubeLit names ci.2 false)

/-- The checker for an instance with cuts and a batch of cubes: as `check`, for the clause set
of the instance together with the clauses of the batch. -/
def checkBatch (I : Inst k) (d : Nat) (ds : List (List (Lit k)) → List (Desc k))
    (cuts : List (Cut k)) (cubes : List Cube) (lrat : String) : Bool :=
  let cc := cuts.map (cutClause I)
  let cls := clauseSet I (ds (cc.filterMap id)) (cc.filterMap id)
  let nd := number cls
  I.legal d && cc.all Option.isSome && checkNum cls nd.1 nd.2
    && Std.Tactic.BVDecide.Reflect.verifyCert (cnfOfDimacs (nd.1 ++ cubeClauses nd.2 cubes)) lrat

end Erdos811.Engine
