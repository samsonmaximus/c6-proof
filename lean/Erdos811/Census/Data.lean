/-
The data of the class (b) case analysis, read from `lean/data/census/*.txt` at elaboration time
(`include_str`), written by `prover/lanes/LLEANQ/make_lean_data.py` from the audit snapshot (LAUD,
28 Nov 21:41) and the selection `prover/lanes/LLEANQ/sel_images.txt`:

* `data/cubes.txt`: `gid pos neg`, the 7,129 certified cube records (status R34, R38 or CERT in
  `LAUD/cube_table.json`) that the selection uses;
* `data/cube_images.txt`: `ci gid q0 … q5 tr`, the 21,211 selected Γ-images: record number `ci`
  (0-based line of `cubes.txt`, whose `gid` must agree) under the colour permutation `a ↦ q_a`,
  composed with the transposition if `tr = 1`;
* `data/singles_finite.txt`, `data/singles_sample.txt`: `cls mask`, the 82 classes without a
  certified cube that have a named finite closure, and the 352 that are closed for sample
  (averaging) families only.

The selection only steers which clauses the formula contains; nothing about it is trusted.
-/
import Erdos811.Census.Basic

namespace Erdos811.Census

/-- The rows of a whitespace-separated table of natural numbers (empty lines are skipped). -/
def parseNatRows (s : String) : List (List Nat) :=
  (s.splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => none
    | toks => some (toks.filterMap String.toNat?)

/-- The certified cube records used (7,129). -/
def certifiedCubes : List CubeRec :=
  (parseNatRows (include_str "../../data/census/cubes.txt")).filterMap fun r =>
    match r with
    | [g, p, n] => some ⟨g, p, n⟩
    | _ => none

/-- The masks of the 82 classes closed individually for finite families. -/
def singlesFiniteMasks : List Nat :=
  (parseNatRows (include_str "../../data/census/singles_finite.txt")).filterMap fun r =>
    match r with
    | [_, m] => some m
    | _ => none

/-- The masks of the 352 classes closed individually for sample families only. -/
def singlesSampleMasks : List Nat :=
  (parseNatRows (include_str "../../data/census/singles_sample.txt")).filterMap fun r =>
    match r with
    | [_, m] => some m
    | _ => none

/-- The 82 supports closed individually for finite families (canonical masks of the audit). -/
def singlesFinite : List (Finset Cell) := singlesFiniteMasks.map maskSet

/-- The 352 supports closed individually for sample families only. -/
def singlesSample : List (Finset Cell) := singlesSampleMasks.map maskSet

/-! ### Group elements from the data -/

/-- The map `i ↦ q_i mod 6`. -/
def funOfList (q : List Nat) (i : Fin 6) : Fin 6 := ⟨q.getD i.val 0 % 6, Nat.mod_lt _ (by decide)⟩

/-- A right inverse of `f` found by search. -/
def invByFind (f : Fin 6 → Fin 6) (j : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun i => f i == j).getD 0

/-- The permutation `i ↦ q_i` (the identity if `q` is not a permutation of `0..5`). -/
def permOfList (q : List Nat) : Equiv.Perm (Fin 6) :=
  if h : (∀ i, invByFind (funOfList q) (funOfList q i) = i) ∧
      (∀ j, funOfList q (invByFind (funOfList q) j) = j) then
    ⟨funOfList q, invByFind (funOfList q), h.1, h.2⟩
  else 1

/-- A selected image: record number `ci` (with its `gid`, for a consistency check) under `g`. -/
structure ImgRec where
  ci : Nat
  gid : Nat
  g : Gam

/-- The selected Γ-images of cubes (21,211). -/
def cubeImages : List ImgRec :=
  (parseNatRows (include_str "../../data/census/cube_images.txt")).filterMap fun r =>
    match r with
    | [ci, gid, q0, q1, q2, q3, q4, q5, tr] =>
      some ⟨ci, gid, (permOfList [q0, q1, q2, q3, q4, q5], tr == 1)⟩
    | _ => none

end Erdos811.Census
