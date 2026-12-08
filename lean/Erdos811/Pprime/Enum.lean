/-
Lemma 8.1 (paper `rainbow_c6.tex`, `lem:enum`, "finite enumeration, by computer"), computable part.

This file imports no Mathlib.  It defines Boolean supports (sets of cells), the number `csB` of common
splits, the conditions (M) and (H) that every support of the table of two balanced words satisfies, the
shapes of the supports with at least three common splits, the action of `Γ = S₆ × ℤ₂` on supports, and
the check `enumCheck` that runs over every support inside one of the 20 masks.  The statement that
`enumCheck = true` gives is `enum_classify` in `Erdos811/Pprime/EnumLemma.lean`.

The 175 orbits of the paper are not needed: the check only asks that every support in a mask with (M) and
(H) is either mapped onto one of the 171 representatives of `reps` (if it has one or two common splits,
with the flag `two` exactly when it has two), or has one of the shapes of `shapeB` (three or more).
-/
import Std
import Erdos811.Pprime.Reps

namespace Erdos811.Pp

/-- A set of cells, as a Boolean function. -/
abbrev Supp := Fin 6 → Fin 6 → Bool

/-- `S` lies in mask `m`. -/
def inMaskAll (m : Nat) (S : Supp) : Bool := allCells.all fun p => !S p.1 p.2 || inMask m p.1 p.2

/-- The number of common splits: the classes `{B, Bᶜ}` (index `m < 10`) with `S` in one of the two masks
of `B`. -/
def csB (S : Supp) : Nat :=
  ((List.range 10).filter fun m => inMaskAll m S || inMaskAll (m + 10) S).length

/-- (M), rows: every row has a cell of `S`. -/
def rowsNE (S : Supp) : Bool := allCols.all fun a => allCols.any fun b => S a b

/-- (M), columns. -/
def colsNE (S : Supp) : Bool := allCols.all fun b => allCols.any fun a => S a b

/-- `S` meets the block `{a | pa a} × {b | pb b}`. -/
def meets (S : Supp) (pa pb : Fin 6 → Bool) : Bool :=
  allCells.any fun p => pa p.1 && pb p.2 && S p.1 p.2

/-- The pairs `(A, C)` of colour sets (bit masks) checked in (H): `0 ∈ A`, `|A| = |C| ≤ 5`. -/
def hallPairs : List (Nat × Nat) :=
  ((List.range 64).flatMap fun A => (List.range 64).map fun C => (A, C)).filter fun p =>
    p.1 % 2 == 1 && popc p.1 == popc p.2 && popc p.1 < 6

/-- (H): for the pairs of `hallPairs`, `S` meets `A × Cᶜ` iff it meets `Aᶜ × C`. -/
def hallB (S : Supp) : Bool :=
  hallPairs.all fun p =>
    meets S (bitIn p.1) (fun b => !bitIn p.2 b) == meets S (fun a => !bitIn p.1 a) (bitIn p.2)

/-- The conditions that the support of the table of two balanced words satisfies. -/
def validB (S : Supp) : Bool := rowsNE S && colsNE S && hallB S

/-- `S ⊆ diag ∪ {(a, b), (b, a)}` for some `a < b` (the diagonal, (T) and (S) of Lemma 8.1). -/
def swapShape (S : Supp) : Bool :=
  allCells.any fun ab => decide (ab.1 < ab.2) && allCells.all fun p =>
    !S p.1 p.2 || decide (p.1 = p.2) || decide (p = ab) || decide (p = (ab.2, ab.1))

/-- The 15 fixed-point-free involutions of the colours. -/
def fpf15 : List (List Nat) :=
  [[1,0,3,2,5,4], [1,0,4,5,2,3], [1,0,5,4,3,2], [2,3,0,1,5,4], [2,4,0,5,1,3], [2,5,0,4,3,1],
   [3,2,1,0,5,4], [3,4,5,0,1,2], [3,5,4,0,2,1], [4,2,1,5,0,3], [4,3,5,1,0,2], [4,5,3,2,0,1],
   [5,2,1,4,3,0], [5,3,4,1,2,0], [5,4,3,2,1,0]]

/-- The map of colours given by a list. -/
def permOf (l : List Nat) (c : Fin 6) : Fin 6 := col (l.getD c.val 0)

/-- The graph `{(a, π a)}`, the permutation matrix of `π`. -/
def graphB (π : Fin 6 → Fin 6) : Supp := fun a b => decide (π a = b)

/-- Equality of supports, cell by cell. -/
def suppEq (S T : Supp) : Bool := allCells.all fun p => S p.1 p.2 == T p.1 p.2

/-- The shapes of Lemma 8.1 with `cs ≥ 4`: (T), (S) or the diagonal (`swapShape`), or (M), the
permutation matrix of a fixed-point-free involution. -/
def shapeB (S : Supp) : Bool := swapShape S || fpf15.any fun l => suppEq S (graphB (permOf l))

/-- The image of `S` under `γ = (π, e) ∈ Γ`: `(π a, π b)` for `e = false`, `(π b, π a)` for `e = true`,
for every cell `(a, b)` of `S`. -/
def img (π : Fin 6 → Fin 6) (e : Bool) (S : Supp) : Supp := fun a' b' =>
  allCells.any fun p => decide (π p.1 = a') && decide (π p.2 = b') && (if e then S p.2 p.1 else S p.1 p.2)

/-- `π` is injective. -/
def injB (π : Fin 6 → Fin 6) : Bool :=
  allCols.all fun a => allCols.all fun b => decide (π a ≠ π b) || decide (a = b)

/-- The cells of a representative. -/
def repSupp (cd : CubeData) : Supp := fun a b => cd.Q.contains (a, b)

/-! ### Untrusted search: a table from supports to representatives -/

/-- A number for a support (36 bits). -/
def codeS (S : Supp) : Nat := allCells.foldl (fun acc p => 2 * acc + (if S p.1 p.2 then 1 else 0)) 0

/-- All permutations of a list. -/
def permsL : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permsL xs).flatMap fun l => (List.range (l.length + 1)).map fun k => l.take k ++ x :: l.drop k

/-- The inverse of a permutation given by a list. -/
def invL (l : List Nat) : List Nat := (List.range 6).map fun a => l.idxOf a

/-- `img (permOf l) e S`, computed with the inverse permutation (used only to build the table). -/
def imgFast (l : List Nat) (e : Bool) (S : Supp) : Supp :=
  let li := invL l
  fun a' b' => if e then S (permOf li b') (permOf li a') else S (permOf li a') (permOf li b')

/-- For every image `γ Q` of a representative, the representative's number, `γ⁻¹` and `e`.  (A function of
`Unit`, so that compiled programs do not compute it when they start.) -/
def lookupTable (_ : Unit) : Std.HashMap Nat (Nat × List Nat × Bool) :=
  (reps.zipIdx).foldl (init := {}) fun t ck =>
    (permsL [0, 1, 2, 3, 4, 5]).foldl (init := t) fun t l =>
      [false, true].foldl (init := t) fun t e =>
        t.insert (codeS (imgFast l e (repSupp ck.1))) (ck.2, invL l, e)

/-! ### The check -/

/-- The classification of one support (`tab` is any table: the result is checked): one or two common splits: a representative with the right flag
and an injective `π` with `img π e S` equal to its cells; three or more: one of the shapes. -/
def classifyOK (tab : Std.HashMap Nat (Nat × List Nat × Bool)) (S : Supp) : Bool :=
  let k := csB S
  if k = 1 ∨ k = 2 then
    match tab[codeS S]? with
    | some (i, l, e) =>
      match reps[i]? with
      | some cd => injB (permOf l) && suppEq (img (permOf l) e S) (repSupp cd) && (cd.two == decide (k = 2))
      | none => false
    | none => false
  else if 3 ≤ k then shapeB S else true

/-- Prepend an element to a tuple. -/
def consF {α : Type} {n : Nat} (x : α) (f : Fin n → α) : Fin (n + 1) → α :=
  fun i => if h : i.val = 0 then x else f ⟨i.val - 1, by omega⟩

/-- All tuples whose `i`-th entry is taken from `opts i`. -/
def piList {α : Type} : (n : Nat) → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [fun i => absurd i.isLt (Nat.not_lt_zero _)]
  | n + 1, opts => (opts 0).flatMap fun x => (piList n (fun i => opts i.succ)).map (consF x)

/-- The rows (as 6-bit masks) of a support in mask `m` that are allowed in row `a`. -/
def rowOpts (m : Nat) (a : Fin 6) : List Nat :=
  (List.range 64).filter fun r => allCols.all fun b => !r.testBit b.val || inMask m a b

/-- The support with the given rows. -/
def suppOfRows (rows : Fin 6 → Nat) : Supp := fun a b => (rows a).testBit b.val

/-- **Lemma 8.1, the computation**: every support inside one of the 20 masks that satisfies (M) and (H)
is classified. -/
def enumCheck (_ : Unit) : Bool :=
  let tab := lookupTable ()
  (List.range 20).all fun m => (piList 6 (rowOpts m)).all fun rows =>
    let S := suppOfRows rows
    !validB S || classifyOK tab S

/-- Statistics (for the report, untrusted): the number of supports in masks with (M), (H), per `csB`. -/
def enumStats (_ : Unit) : List (Nat × Nat) :=
  let all := (List.range 20).flatMap fun m => ((piList 6 (rowOpts m)).map suppOfRows).filter validB
  (List.range 11).map fun k => (k, (all.filter fun S => csB S == k).length)

end Erdos811.Pp
