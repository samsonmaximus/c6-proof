/-
Negative tests of the checker of the standard instances (lane L-LEAN-STD).  A small batch (the
first three cubes of the M1 cover, `lean/data/std/test/cubes3.txt`) with its LRAT proof
(`m1_3.lratz`, compact encoding) is accepted; the checker rejects it with the rule of record
switched off, with the other pool, at another standard cell, with an extra cube (a split-compatible
support, which is not refuted), with one byte of the proof changed, and with half of the proof.
No Mathlib.  Seven `native_decide` (not used by any theorem of the project).
-/
import Erdos811.Std.Check
import Erdos811.Std.Pools

namespace Erdos811.Std.Test

open Erdos811.Std

def cubes3 : List (Nat × Nat) := cubesOfText (include_str "../../data/std/test/cubes3.txt")
def proof3 : String := include_str "../../data/std/test/m1_3.lratz"
def proof3bad : String := include_str "../../data/std/test/m1_3_bad.lratz"
/-- The split-compatible support `B × B ∪ Bᶜ × Bᶜ`, `B = {0, 1, 2}`, as a full cube. -/
def scCube : Nat × Nat := (61083775431, 2 ^ 36 - 1 - 61083775431)

theorem genuine : checkStd3 0 0 1 true pool3diag cubes3 proof3 = true := by native_decide
theorem no_rule : checkStd3 0 0 1 false pool3diag cubes3 proof3 = false := by native_decide
theorem other_pool : checkStd3 0 0 1 true pool3off cubes3 proof3 = false := by native_decide
theorem other_cell : checkStd3 0 1 2 true pool3diag cubes3 proof3 = false := by native_decide
theorem extra_cube : checkStd3 0 0 1 true pool3diag (cubes3 ++ [scCube]) proof3 = false := by
  native_decide
theorem corrupted : checkStd3 0 0 1 true pool3diag cubes3 proof3bad = false := by native_decide
theorem truncated :
    checkStd3 0 0 1 true pool3diag cubes3 (String.ofList (proof3.toList.take (proof3.length / 2))) = false := by
  native_decide

end Erdos811.Std.Test
