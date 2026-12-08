/-
The 335 formulas of the class (a) check (lane L-LEAN-QA), computable, no Mathlib (precompiled).

* `fbCl b` (`b = 0`: base `(012)(345)`, `b = 1`: base `(012345)`): the scope (`fbScopeN`), all
  `1440 · 355` images of the cubes and all `1440 · 179` images of the listed supports, under the six
  unit literals of the base permutation (`underUnits` drops the clauses that a unit satisfies).
* `pieceCl s k` (`k < 333`): the scope with NONF and LEX (`baseN`) and the blocking clauses of the
  records of piece `k` (read from the record string `s`), under the literals of the `k`-th leaf of the
  split tree.

The record string is passed as an argument (it is `recData` of `Erdos811/QA/RecData.lean`, which is not
precompiled), so that this module stays small.
-/
import Erdos811.QA.Core
import Erdos811.QA.Tree
import Erdos811.QA.FData

namespace Erdos811.QA

/-! ### The split tree -/

/-- The cubes of the leaves of a tree, left to right (`lo` first), literals from the root down. -/
def cubesOf : STree → List (List Int)
  | .leaf => [[]]
  | .node v lo hi => (cubesOf lo).map (nl v :: ·) ++ (cubesOf hi).map (pl v :: ·)

/-- The cubes of the 333 pieces. -/
def pieceCubes : Array (List Int) := (cubesOf tree).toArray

def pieceCube (k : Nat) : List Int := pieceCubes[k]?.getD []

/-! ### Records -/

/-- A record: the image `img` (a 36-bit mask), the group element `itG h`, the tag. -/
structure RecN where
  img : Nat
  h : Nat
  tag : Nat
deriving Inhabited, Repr, DecidableEq

/-- The record at position `i` of the byte array (9 digits of 6 bits, least significant first). -/
def decodeRecAt (b : ByteArray) (i : Nat) : RecN :=
  let v := (List.range 9).foldr (fun j acc => acc * 64 + ((b.get! (9 * i + j)).toNat - 48)) 0
  ⟨v % 2 ^ 36, v / 2 ^ 36 % 2 ^ 11, v / 2 ^ 47⟩

/-- The records `start, …, start + cnt - 1` of the record string. -/
def recsOf (s : String) (start cnt : Nat) : List RecN :=
  let b := s.toUTF8
  (List.range cnt).map fun i => decodeRecAt b (start + i)

/-- The records of piece `k`. -/
def pieceRecs (s : String) (k : Nat) : List RecN := recsOf s (pieceStart[k]?.getD 0) (pieceCount[k]?.getD 0)

/-- All records, piece by piece. -/
def allRecs (s : String) : List RecN := (List.range 333).flatMap (pieceRecs s)

/-! ### The formulas -/

/-- The clauses of piece `k` before the units. -/
def pieceBody (s : String) (k : Nat) : List (List Int) :=
  baseN ++ (pieceRecs s k).map fun r => blockCl r.h r.img

def pieceCl (s : String) (k : Nat) : List (List Int) := underUnits (pieceCube k) (pieceBody s k)

/-- The base permutations as tables: `(012)(345)` and `(012345)`. -/
def baseT (b : Nat) : Array Nat := if b = 0 then #[1, 2, 0, 4, 5, 3] else #[1, 2, 3, 4, 5, 0]

def baseLits (b : Nat) : List Int := (List.range 6).map fun r => pl (6 * r + ap (baseT b) r)

def cubeCls : List (List Int) :=
  cubesN.flatMap fun cu => (List.range 1440).map fun h => cubeImgCl h cu.pos cu.neg

def listedCls : List (List Int) :=
  listedN.flatMap fun R => (List.range 1440).map fun h => blockCl h R

def fbBody : List (List Int) := fbScopeN ++ cubeCls ++ listedCls

def fbCl (b : Nat) : List (List Int) := underUnits (baseLits b) fbBody

/-! ### The checks -/

def checkPiece (s : String) (k : Nat) (cert : String) : Bool := verifyBinZ (pieceCl s k) cert
def checkPieceBin (s : String) (k : Nat) (cert : String) : Bool := verifyBin (pieceCl s k) cert
def checkPieceText (s : String) (k : Nat) (cert : String) : Bool := verifyText (pieceCl s k) cert
def checkFb (b : Nat) (cert : String) : Bool := verifyBinZ (fbCl b) cert
def checkFbBin (b : Nat) (cert : String) : Bool := verifyBin (fbCl b) cert
def checkFbText (b : Nat) (cert : String) : Bool := verifyText (fbCl b) cert

end Erdos811.QA
