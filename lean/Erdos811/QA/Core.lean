/-
The computable part of the class (a) completeness check (lane L-LEAN-QA).  No Mathlib: this module is
compiled to native code (`precompileModules`, library `Erdos811QAEngine` of `lakefile.toml`), so that
`native_decide` runs the clause generators and the LRAT checker compiled.

Variables (0-based; DIMACS variable `v + 1`), as in `Erdos811/Census/Gen.lean`:
* `c < 36`: the cell with bit index `c = 6a + b` is in the support `T`;
* `36 + j` (`j < 720`): the `j`-th permutation of `permsOfList (List.finRange 6)` lies inside `T`;
* `36 + 720 + 37k + j`: prefix variables of the LEX clauses of the `k`-th element of Γ.

Permutations are tables `List Nat` / `Array Nat` (`p[i]` is the image of `i`).  Every generator here has a
twin in the Mathlib part (`Erdos811/Census/Gen.lean` or `Erdos811/QA/Defs.lean`) whose meaning is proved;
`Erdos811/QA/Bridge.lean` proves the two equal by one closed computation, so nothing here is trusted.

Two orderings of Γ occur:
* `gamAtN k` mirrors `Census.gamAt k` (order of Mathlib's `permsOfList`), used by the LEX clauses;
* `itG k` is the order of the L-QA data (`itertools.permutations(range 6)`, then the transposition bit),
  used by the record data (`h`) and by the cube and listed images.
-/
import Erdos811.Lrat
import Erdos811.Masks
import Erdos811.QA.Inflate

namespace Erdos811.QA

open Std.Sat Std.Tactic.BVDecide

/-- The positive DIMACS literal of the 0-based variable `v` (as `Census.pl`). -/
def pl (v : Nat) : Int := (v : Int) + 1
/-- The negative DIMACS literal of the 0-based variable `v` (as `Census.nl`). -/
def nl (v : Nat) : Int := -((v : Int) + 1)

/-! ### Permutations as tables -/

/-- The image of `y` under the transposition `(a b)`. -/
def swapT (a b y : Nat) : Nat := if y = a then b else if y = b then a else y

/-- Mirror of Mathlib's `permsOfList` (`Equiv.swap a b * f` has the table `f.map (swapT a b)`). -/
def permsOfListN : List Nat → List (List Nat)
  | [] => [[0, 1, 2, 3, 4, 5]]
  | a :: l =>
    let r := permsOfListN l
    r ++ l.flatMap fun b => r.map fun f => f.map (swapT a b)

/-- The 720 permutations in the order of `Census.allPerms`. -/
def permsN : Array (Array Nat) := ((permsOfListN [0, 1, 2, 3, 4, 5]).map List.toArray).toArray

/-- The `j`-th permutation (the identity out of range, as `Census.permAt`). -/
def permAtN (j : Nat) : Array Nat := permsN[j]?.getD #[0, 1, 2, 3, 4, 5]

/-- Application of a table. -/
@[inline] def ap (p : Array Nat) (i : Nat) : Nat := p[i]?.getD 0

/-- The inverse table. -/
def invT (p : Array Nat) : Array Nat :=
  (List.range 6).toArray.map fun j => ((List.range 6).find? fun i => ap p i == j).getD 0

/-- An element of Γ: a table and the transposition bit. -/
abbrev GamN := Array Nat × Bool

/-- The `k`-th element of Γ in the order of `Census.gamAt`. -/
def gamAtN (k : Nat) : GamN := (permAtN (k / 2), k % 2 == 1)

/-- The action on bit indices (as `Census.act` on cells). -/
def actN (g : GamN) (c : Nat) : Nat :=
  if g.2 then 6 * ap g.1 (c % 6) + ap g.1 (c / 6) else 6 * ap g.1 (c / 6) + ap g.1 (c % 6)

def ginvN (g : GamN) : GamN := (invT g.1, g.2)

/-! ### Scope and LEX clauses (mirrors of `Census.permCl`, `totCl`, `nscCl`, `lexCl`) -/

def pVar (j : Nat) : Nat := 36 + j
def eVar (k j : Nat) : Nat := 36 + 720 + 37 * k + j

def fin6 (n : Nat) : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by decide)⟩

def permClN : List (List Int) :=
  (List.range 720).flatMap fun j => (List.range 6).map fun r => [nl (pVar j), pl (6 * r + ap (permAtN j) r)]

def totClN : List (List Int) :=
  (List.range 36).map fun c =>
    nl c :: ((List.range 720).filter fun j => ap (permAtN j) (c / 6) == c % 6).map fun j => pl (pVar j)

def nscClN : List (List Int) :=
  (List.range 20).map fun k => ((List.range 36).filter fun c => !inMask k (fin6 (c / 6)) (fin6 (c % 6))).map pl

def lexStepN (k : Nat) (g : GamN) (j : Nat) : List (List Int) :=
  let x := 35 - j
  let y := actN (ginvN g) (35 - j)
  if y = x then [[nl (eVar k j), pl (eVar k (j + 1))]]
  else [[nl (eVar k j), nl x, pl y],
        [nl (eVar k j), nl x, nl y, pl (eVar k (j + 1))],
        [nl (eVar k j), pl x, pl y, pl (eVar k (j + 1))]]

def lexForN (k : Nat) (g : GamN) : List (List Int) :=
  [pl (eVar k 0)] :: (List.range 36).flatMap (lexStepN k g)

def lexClN : List (List Int) := (List.range 1440).flatMap fun k => lexForN k (gamAtN k)

/-! ### Class (a) clauses -/

/-- DIAGA: some diagonal cell is absent. -/
def diagACl : List Int := (List.range 6).map fun a => nl (7 * a)

/-- A permutation table of cycle type `(3,3)` or `(6)`: no fixed point and no 2-cycle. -/
def isForcingT (p : Array Nat) : Bool := (List.range 6).all fun i => ap p i != i && ap p (ap p i) != i

/-- NONF: no permutation of type `(3,3)` or `(6)` lies inside `T` (one clause per such permutation). -/
def nonfCl : List (List Int) :=
  ((List.range 720).filter fun j => isForcingT (permAtN j)).map fun j =>
    (List.range 6).map fun r => nl (6 * r + ap (permAtN j) r)

/-- The scope part of every non-forcing piece. -/
def baseN : List (List Int) := permClN ++ totClN ++ nscClN ++ [diagACl] ++ nonfCl ++ lexClN

/-- The scope part of the forcing formulas (no LEX, no NONF). -/
def fbScopeN : List (List Int) := permClN ++ totClN ++ nscClN ++ [diagACl]

/-! ### Γ in the order of the data -/

/-- Lexicographic permutations (as `itertools.permutations`), with fuel. -/
def lexPermsAux : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, l => l.flatMap fun a => (lexPermsAux n (l.erase a)).map (a :: ·)

/-- The 720 permutations in the order of `itertools.permutations(range(6))`. -/
def itPerms : Array (Array Nat) := ((lexPermsAux 6 [0, 1, 2, 3, 4, 5]).map List.toArray).toArray

/-- The `k`-th element of Γ in the order of the L-QA data (`gen_phia.G`). -/
def itG (k : Nat) : GamN := (itPerms[k / 2]?.getD #[0, 1, 2, 3, 4, 5], k % 2 == 1)

/-- Cell maps of the 1440 elements `itG k`: `cmapTab[k][c] = actN (itG k) c`. -/
def cmapTab : Array (Array Nat) :=
  (List.range 1440).toArray.map fun k => (List.range 36).toArray.map (actN (itG k))

/-- `cm k c = actN (itG k) c` (for `k < 1440`, `c < 36`). -/
@[inline] def cm (k c : Nat) : Nat := (cmapTab[k]?.getD #[])[c]?.getD 0

/-- The clause "`T` is not the image of the support with mask `I` under `itG h`". -/
def blockCl (h I : Nat) : List Int :=
  (List.range 36).map fun c => if I.testBit c then nl (cm h c) else pl (cm h c)

/-- The clause "`T` does not lie in the image of the cube `(pos, neg)` under `itG h`". -/
def cubeImgCl (h pos neg : Nat) : List Int :=
  ((List.range 36).filter pos.testBit).map (fun c => nl (cm h c)) ++
  ((List.range 36).filter neg.testBit).map (fun c => pl (cm h c))

/-! ### Formulas under unit literals -/

/-- The clauses of `body` that no literal of `units` satisfies, then the units. -/
def underUnits (units : List Int) (body : List (List Int)) : List (List Int) :=
  body.filter (fun c => !c.any fun l => units.contains l) ++ units.map fun l => [l]

/-! ### LRAT checking -/

/-- Bytes of a string whose characters are all `< 256` (one byte per character). -/
def latin1Bytes (s : String) : ByteArray := s.foldl (fun b c => b.push c.toNat.toUInt8) ByteArray.empty

/-- The core LRAT checker on a binary LRAT proof stored as a latin-1 string. -/
def verifyBin (cls : List (List Int)) (cert : String) : Bool :=
  match LRAT.parseLRATProof (latin1Bytes cert) with
  | .ok p => LRAT.check p (cnfOfDimacs cls)
  | .error _ => false

/-- The core LRAT checker on a deflated binary LRAT proof stored as a latin-1 string. -/
def verifyBinZ (cls : List (List Int)) (cert : String) : Bool :=
  match LRAT.parseLRATProof (Inflate.inflate (latin1Bytes cert)) with
  | .ok p => LRAT.check p (cnfOfDimacs cls)
  | .error _ => false

/-- The core LRAT checker on a text LRAT proof. -/
def verifyText (cls : List (List Int)) (cert : String) : Bool := Reflect.verifyCert (cnfOfDimacs cls) cert

theorem dimacsUnsat_of_verifyBin {cls : List (List Int)} {cert : String} (h : verifyBin cls cert = true) :
    DimacsUnsat cls := by
  apply dimacsUnsat_of_unsat
  unfold verifyBin at h
  split at h
  · exact LRAT.check_sound _ _ h
  · cases h

theorem dimacsUnsat_of_verifyBinZ {cls : List (List Int)} {cert : String} (h : verifyBinZ cls cert = true) :
    DimacsUnsat cls := by
  apply dimacsUnsat_of_unsat
  unfold verifyBinZ at h
  split at h
  · exact LRAT.check_sound _ _ h
  · cases h

theorem dimacsUnsat_of_verifyText {cls : List (List Int)} {cert : String} (h : verifyText cls cert = true) :
    DimacsUnsat cls := dimacsUnsat_of_verifyCert cls cert h

/-! ### DIMACS output (for the external solver) -/

def maxVar (cls : List (List Int)) : Nat := cls.foldl (fun m c => c.foldl (fun m i => max m i.natAbs) m) 0

def dimacsOf (cls : List (List Int)) : String :=
  let body := cls.foldl (fun s c => (c.foldl (fun s i => s ++ toString i ++ " ") s) ++ "0\n") ""
  s!"p cnf {maxVar cls} {cls.length}\n" ++ body

end Erdos811.QA
