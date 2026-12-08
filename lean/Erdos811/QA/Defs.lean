/-
The statement objects of the class (a) completeness (lane L-LEAN-QA): `Forcing`, the data lists `cubesA`
(355), `listedA` (179), `nfRecords` (737,103), `namedQD` (3), `namedQR` (51), and the group elements of the
data order (`gamIt`).

The lists are decoded from the L-QA data (`scripts/mk_data.py`: `Erdos811/QA/FData.lean` and
`data/qa/records.txt`); their counts are asserted in `Erdos811/QA/Counts.lean`.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Erdos811.Census.Data
import Erdos811.Census.Excluded
import Erdos811.QA.Pieces
import Erdos811.QA.RecData

namespace Erdos811.QA

open Erdos811.Census

/-- The cells `(i, σ i)` of a permutation. -/
def permCells (σ : Equiv.Perm (Fin 6)) : Finset Cell := Finset.univ.image fun i => (i, σ i)

/-- `S` is forcing: it contains a permutation of cycle type `(3,3)` or `(6)`. -/
def Forcing (S : Finset Cell) : Prop :=
  ∃ σ : Equiv.Perm (Fin 6), (σ.cycleType = {3, 3} ∨ σ.cycleType = {6}) ∧ permCells σ ⊆ S

/-! ### The cubes and listed supports of the forcing part -/

/-- A cube of class (a) with its tags: `off` (standard literal off the diagonal; `false`: on the diagonal),
`level` (1, or 2 for the cubes that rest on the rule of record), and the cube itself (`gid` = index). -/
structure CubeA where
  idx : Nat
  off : Bool
  level : Nat
  cube : CubeRec

/-- The 355 cubes of class (a) (L-QA `forcing.json`, from `LQH/qa_state/state_af.pkl`). -/
def cubesA : List CubeA := cubesN.map fun c => ⟨c.idx, c.off, c.level, ⟨c.idx, c.pos, c.neg⟩⟩

/-- The 179 listed supports. -/
def listedA : List (Finset Cell) := listedN.map maskSet

/-! ### The records of the non-forcing part -/

/-- The five tables of record: `S1` (`-m`, no rule, 2-covering) on and off the diagonal, `M1` (`+m`, rule
of record, 2-covering), `M2` (`+m`, rule of record, 3-covering) on and off the diagonal. -/
inductive Tab where
  | S1diag | S1off | M1 | M2diag | M2off
deriving DecidableEq, Repr

def tabOf : Nat → Tab
  | 0 => .S1diag
  | 1 => .S1off
  | 2 => .M1
  | 3 => .M2diag
  | _ => .M2off

/-- The 737,103 batch records: the table, and the standard image `I_k` certified by the batch. -/
def nfRecords : List (Tab × Finset Cell) :=
  ((allRecs recData).filter fun r => r.tag < 5).map fun r => (tabOf r.tag, maskSet r.img)

/-- The 3 named supports closed by lane L-QD (stars), as the residue masks of `LQH/residue_final.json`. -/
def namedQD : List (Finset Cell) := ((allRecs recData).filter fun r => r.tag == 5).map fun r => maskSet r.img

/-- The 51 named supports closed by lane L-QR (trees). -/
def namedQR : List (Finset Cell) := ((allRecs recData).filter fun r => r.tag == 6).map fun r => maskSet r.img

/-! ### Γ in the order of the data -/

/-- The `k`-th element of Γ in the order of the L-QA data (`gen_phia.G`: the `k/2`-th permutation of
`itertools.permutations(range(6))`, with the transposition if `k` is odd). -/
def gamIt (k : Nat) : Gam := (permOfList (itPerms[k / 2]?.getD #[0, 1, 2, 3, 4, 5]).toList, k % 2 == 1)

/-- The base permutations `(012)(345)` and `(012345)`. -/
def base33 : Equiv.Perm (Fin 6) := permOfList [1, 2, 0, 4, 5, 3]
def base6 : Equiv.Perm (Fin 6) := permOfList [1, 2, 3, 4, 5, 0]

def baseP (b : Nat) : Equiv.Perm (Fin 6) := if b = 0 then base33 else base6

end Erdos811.QA
