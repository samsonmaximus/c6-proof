/-
The CNF Φ_b, generated in Lean from the definitions and the data (lane L-LEAN-Q2).

This replaces `data/phi_b.cnf` of L-LEAN-Q: the LRAT proof is checked directly against
`genClauses`, so there is no separate file whose meaning would have to be matched.

Variables (0-based; DIMACS variable `v + 1`; `pl v` and `nl v` are the two DIMACS literals of `v`):
* `idx s` (`0..35`): the cell `s` is in the support `T`;
* `pVar j = 36 + j` (`j < nP = 720`): the permutation `permAt j` lies inside `T`;
* `eVar k j = 36 + nP + 37k + j` (`j ≤ 36`): `T` and `gamAt k • T` agree on the bits `35, …, 36 - j`.

Clause families:
* `diagCl`  `T(a,a)`;
* `permCl`  `P_j → T(r, σ_j r)`;
* `totCl`   `T(s) → ⋁ {P_j | σ_j s.1 = s.2}`;
* `nscCl`   `⋁ {T(s) | s ∉ mask k}` for the 20 masks;
* `lexCl`   for every `g ∈ Γ`: `key T ≤ key (g • T)`, `key` the number with bit `6a+b` for cell
            `(a,b)` (the audit's canonical form is the minimum), as a chain from bit 35 down;
* `cubeCl`  for every selected image `(c, g)`: `¬ (g • c.pos ⊆ T ∧ g • c.neg ∩ T = ∅)`;
* `singleFinCl`, `singleSmpCl`  `T ≠ R` for the 82 and the 352 single masks `R`.
-/
import Erdos811.Census.Data

namespace Erdos811.Census

/-- The positive DIMACS literal of the 0-based variable `v`. -/
def pl (v : Nat) : Int := (v : Int) + 1
/-- The negative DIMACS literal of the 0-based variable `v`. -/
def nl (v : Nat) : Int := -((v : Int) + 1)

/-- All 36 cells. -/
def allCells : List Cell := (List.finRange 6).flatMap fun a => (List.finRange 6).map fun b => (a, b)

theorem mem_allCells (s : Cell) : s ∈ allCells := by
  simp [allCells, List.mem_flatMap]

/-- All 720 permutations of the colours. -/
def allPerms : List (Equiv.Perm (Fin 6)) := permsOfList (List.finRange 6)

theorem mem_allPerms (σ : Equiv.Perm (Fin 6)) : σ ∈ allPerms :=
  mem_permsOfList_of_mem fun x _ => List.mem_finRange x

/-- The number of permutation variables. -/
def nP : Nat := allPerms.length

def allPermsArr : Array (Equiv.Perm (Fin 6)) := allPerms.toArray

/-- The `j`-th permutation. -/
def permAt (j : Nat) : Equiv.Perm (Fin 6) := allPermsArr[j]?.getD 1

/-- All 1440 elements of Γ. -/
def allGam : List Gam := allPerms.flatMap fun p => [(p, false), (p, true)]

/-- The number of group elements in the symmetry breaking. -/
def nG : Nat := allGam.length

def allGamArr : Array Gam := allGam.toArray

/-- The `k`-th group element. -/
def gamAt (k : Nat) : Gam := allGamArr[k]?.getD (1, false)

/-- The variable "permutation `j` lies inside `T`". -/
def pVar (j : Nat) : Nat := 36 + j

/-- The variable "prefix of length `j` equal" of the `k`-th group element. -/
def eVar (k j : Nat) : Nat := 36 + nP + 37 * k + j

def diagCl : List (List Int) := (List.finRange 6).map fun a => [pl (idx (a, a))]

def permCl : List (List Int) :=
  (List.range nP).flatMap fun j => (List.finRange 6).map fun r => [nl (pVar j), pl (idx (r, permAt j r))]

def totCl : List (List Int) :=
  allCells.map fun s =>
    nl (idx s) :: ((List.range nP).filter fun j => permAt j s.1 == s.2).map fun j => pl (pVar j)

def nscCl : List (List Int) :=
  (List.finRange 20).map fun (k : Fin 20) => (allCells.filter fun s => !inMask k s.1 s.2).map fun s => pl (idx s)

/-- The `j`-th compared position: bit `35 - j`. -/
def posCell (j : Nat) : Cell := cellOf (35 - j)

/-- The clauses of position `j` of the comparison of `T` with `g • T`: bit `x = 35 - j` of `T`
against bit `y` of `T`, where `y` is the cell that `g` maps to `x`, i.e. bit `x` of `g • T`. -/
def lexStep (k : Nat) (g : Gam) (j : Nat) : List (List Int) :=
  let x := 35 - j
  let y := idx (act (ginv g) (posCell j))
  if y = x then [[nl (eVar k j), pl (eVar k (j + 1))]]
  else [[nl (eVar k j), nl x, pl y],
        [nl (eVar k j), nl x, nl y, pl (eVar k (j + 1))],
        [nl (eVar k j), pl x, pl y, pl (eVar k (j + 1))]]

def lexFor (k : Nat) (g : Gam) : List (List Int) :=
  [pl (eVar k 0)] :: (List.range 36).flatMap (lexStep k g)

def lexCl : List (List Int) := (List.range nG).flatMap fun k => lexFor k (gamAt k)

/-- The clause "`T` does not lie in the image `g • c`". -/
def cubeClause (c : CubeRec) (g : Gam) : List Int :=
  ((allCells.filter fun s => c.pos.testBit (idx s)).map fun s => nl (idx (act g s))) ++
  ((allCells.filter fun s => c.neg.testBit (idx s)).map fun s => pl (idx (act g s)))

def certifiedCubesArr : Array CubeRec := certifiedCubes.toArray

/-- The cube record of a selected image, if its index and `gid` are consistent. -/
def imgCube (r : ImgRec) : Option CubeRec :=
  match certifiedCubesArr[r.ci]? with
  | some c => if c.gid = r.gid then some c else none
  | none => none

def cubeCl : List (List Int) := cubeImages.filterMap fun r => (imgCube r).map fun c => cubeClause c r.g

/-- The clause "`T` is not the support with mask `R`". -/
def singleClause (R : Nat) : List Int :=
  allCells.map fun s => if R.testBit (idx s) then nl (idx s) else pl (idx s)

def singleFinCl : List (List Int) := singlesFiniteMasks.map singleClause
def singleSmpCl : List (List Int) := singlesSampleMasks.map singleClause

/-- Φ_b. -/
def genClauses : List (List Int) :=
  diagCl ++ permCl ++ totCl ++ nscCl ++ lexCl ++ cubeCl ++ singleFinCl ++ singleSmpCl

/-- DIMACS text of `genClauses` (for the external solver and proof checker). -/
def genDimacs : String :=
  let nv := genClauses.foldl (fun m c => c.foldl (fun m i => max m i.natAbs) m) 0
  let body := genClauses.map fun c => String.intercalate " " (c.map toString) ++ " 0\n"
  s!"p cnf {nv} {genClauses.length}\n" ++ String.join body

end Erdos811.Census
