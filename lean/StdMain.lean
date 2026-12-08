/-
`lake exe stdengine dimacs KIND RULE POOL CUBES OUT.cnf` : writes the clause set that
`Erdos811.Std.checkStd3` / `checkStd4` give to `Engine.checkBatch` (lane L-LEAN-STD).
KIND is `3:a,b,c` or `4:a,b,c1,c2`, RULE is `0` or `1`, POOL a file of cut vectors (one per
line), CUBES a file of lines `pos neg` (36-bit masks) or `-` for no cubes.  The first comment
line lists the DIMACS numbers of the 36 cell variables `Q 0 1 a b` (cell `6a + b`).

`lake exe stdengine check KIND RULE POOL CUBES PROOF.lratz` : runs the checker, compiled
(timing only; the theorems use `native_decide` on the same function).

Nothing here is trusted: this program only prints what the Lean functions define.
-/
import Erdos811.Std.Check

open Erdos811 Erdos811.Engine Erdos811.Std

def parseKind (s : String) : Option (Nat × List Nat) :=
  match s.splitOn ":" with
  | [w, cs] => some (w.toNat!, (cs.splitOn ",").map String.toNat!)
  | _ => none

def readCubes (p : String) : IO (List (Nat × Nat)) := do
  if p == "-" then return []
  let s ← IO.FS.readFile p
  return (parseIntRows s).toList.filterMap fun r =>
    match r.toList with
    | [a, b] => some (a.toNat, b.toNat)
    | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dimacs", kind, rule, poolP, cubesP, outP] =>
    let pool ← IO.FS.readFile poolP
    let cubes ← readCubes cubesP
    let t0 ← IO.monoMsNow
    let r := match parseKind kind with
      | some (3, [a, b, c]) => some (dimacs3 (toCol a) (toCol b) (toCol c) (rule == "1") pool cubes,
          legal3 (toCol a) (toCol b) (toCol c))
      | some (4, [a, b, c1, c2]) => some (dimacs4 (toCol a) (toCol b) (toCol c1) (toCol c2) (rule == "1") pool cubes,
          legal4 (toCol a) (toCol b) (toCol c1) (toCol c2))
      | _ => none
    match r with
    | none => IO.eprintln "bad kind"; return 2
    | some ((dim, nv, qs, bad), leg) =>
      let h ← IO.FS.Handle.mk outP .write
      h.putStrLn ("c qvars " ++ String.intercalate " " (qs.map toString))
      h.putStrLn s!"c cubes {cubes.length} failing_cuts {bad} legal {leg}"
      h.putStrLn s!"p cnf {nv} {dim.length}"
      for c in dim do
        h.putStrLn (String.intercalate " " (c.map toString) ++ " 0")
      let t1 ← IO.monoMsNow
      IO.println s!"clauses {dim.length} variables {nv} failing_cuts {bad} legal {leg} ms {t1 - t0}"
      return 0
  | ["check", kind, rule, poolP, cubesP, proofP] =>
    let pool ← IO.FS.readFile poolP
    let cubes ← readCubes cubesP
    let pf ← IO.FS.readFile proofP
    let t0 ← IO.monoMsNow
    let ok := match parseKind kind with
      | some (3, [a, b, c]) => checkStd3 (toCol a) (toCol b) (toCol c) (rule == "1") pool cubes pf
      | some (4, [a, b, c1, c2]) => checkStd4 (toCol a) (toCol b) (toCol c1) (toCol c2) (rule == "1") pool cubes pf
      | _ => false
    let t1 ← IO.monoMsNow
    IO.println s!"check {ok} ms {t1 - t0}"
    return if ok then 0 else 1
  | _ => IO.eprintln "usage: stdengine dimacs KIND RULE POOL CUBES OUT | stdengine check KIND RULE POOL CUBES PROOF"; return 2
