/-
`lake exe lratcheck FILE.cnf FILE.lrat` : runs the LRAT checker of Lean core, compiled, on a DIMACS
file and a (renumbered, see scripts/lrat_renumber.py) LRAT proof.  Prints the result and timings.
This is the "compiled code" option of BLUEPRINT.md §(b): no theorem is produced; what is trusted is
the Lean compiler and runtime, and this file (reading the two files), besides the kernel-checked
soundness theorem `Std.Tactic.BVDecide.LRAT.check_sound`.
-/
import Erdos811.Lrat

open Std.Tactic.BVDecide Erdos811

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, lratPath] =>
    let t0 ← IO.monoMsNow
    let cls := parseDimacs (← IO.FS.readFile cnfPath)
    let cnf := cnfOfDimacs cls
    let t1 ← IO.monoMsNow
    IO.println s!"parsed CNF: {cls.length} clauses in {t1 - t0} ms"
    let proof ← LRAT.loadLRATProof lratPath
    let t2 ← IO.monoMsNow
    IO.println s!"parsed LRAT: {proof.size} actions in {t2 - t1} ms"
    let ok := LRAT.check proof cnf
    let t3 ← IO.monoMsNow
    IO.println s!"check = {ok} in {t3 - t2} ms"
    return if ok then 0 else 1
  | _ =>
    IO.eprintln "usage: lratcheck FILE.cnf FILE.lrat"
    return 2
