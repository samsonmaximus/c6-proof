/-
`lake exe engine emit CERT.json OUT.cnf` : writes the clause set that `Erdos811.Engine` defines for
the certificate (the Lean function is the specification of the clause set; this executable only
prints it so that a SAT solver can refute it).

`lake exe engine check CERT.json PROOF.lrat DEPTH` : runs the checker `Engine.check`, compiled.
For timing only; the theorems use `native_decide` on the same function.
-/
import Erdos811.Engine.Cert
import Erdos811.Engine.Cube

open Erdos811 Erdos811.Engine

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", certPath, outPath] =>
    match loadCert (← IO.FS.readFile certPath) with
    | .error e => IO.eprintln s!"cannot load: {e}"; return 2
    | .ok L =>
      let t0 ← IO.monoMsNow
      let cc := L.cuts.map (cutClause L.I)
      let bad := (cc.zipIdx.filter fun p => p.1.isNone).map (·.2)
      IO.println s!"k = {L.k}, nodes = {L.I.nodes.size}, cuts (with images) = {L.cuts.length}, cuts failing = {bad.length} {bad.take 10}"
      IO.println s!"legal 6: {L.I.legal 6}, legal 7: {L.I.legal 7}, max base = {(L.I.defs.toList.map (·.base.length)).foldl max 0}"
      let (dim, nv) := L.dimacs
      let t1 ← IO.monoMsNow
      IO.println s!"clauses = {dim.length}, variables = {nv}, {t1 - t0} ms"
      let h ← IO.FS.Handle.mk outPath .write
      h.putStrLn s!"p cnf {nv} {dim.length}"
      for c in dim do
        h.putStrLn (String.intercalate " " (c.map toString) ++ " 0")
      return 0
  | ["check", certPath, lratPath, d] =>
    match loadCert (← IO.FS.readFile certPath) with
    | .error e => IO.eprintln s!"cannot load: {e}"; return 2
    | .ok L =>
      let t0 ← IO.monoMsNow
      let ok := check L.I d.toNat! (descs L.I) L.cuts (← IO.FS.readFile lratPath)
      let t1 ← IO.monoMsNow
      IO.println s!"check = {ok} in {t1 - t0} ms"
      return if ok then 0 else 1
  | ["emitcube", certPath, outPath] =>
    match loadUCert (← IO.FS.readFile certPath) with
    | .error e => IO.eprintln s!"cannot load: {e}"; return 2
    | .ok U =>
      let t0 ← IO.monoMsNow
      let L := U.L
      let cc := L.cuts.map (cutClause L.I)
      let bad := (cc.zipIdx.filter fun p => p.1.isNone).map (·.2)
      IO.println s!"k = {L.k}, nodes = {L.I.nodes.size}, cuts (images) = {L.cuts.length}, cuts failing = {bad.length} {bad.take 10}, cubes = {U.cubes.length}"
      IO.println s!"legal 2: {L.I.legal 2}, legal 3: {L.I.legal 3}, legal 6: {L.I.legal 6}, max base = {(L.I.defs.toList.map (·.base.length)).foldl max 0}"
      let (dim, nv) := U.dimacs
      let t1 ← IO.monoMsNow
      let ncut := (cc.filterMap id).length
      let nbatch := 1 + (U.cubes.map fun cb => cb.1.length + cb.2.length).foldl (· + ·) 0
      IO.println s!"clauses = {dim.length}, variables = {nv}, cut clauses = {ncut}, {t1 - t0} ms"
      let h ← IO.FS.Handle.mk outPath .write
      -- comment for the scripts: the cut clauses are the `ncut` clauses before the batch clauses
      h.putStrLn s!"c cuts {ncut} batchmax {nbatch}"
      h.putStrLn s!"p cnf {nv} {dim.length}"
      for c in dim do
        h.putStrLn (String.intercalate " " (c.map toString) ++ " 0")
      return 0
  | ["checkcube", certPath, lratPath, d] =>
    match loadUCert (← IO.FS.readFile certPath) with
    | .error e => IO.eprintln s!"cannot load: {e}"; return 2
    | .ok U =>
      let lrat ← IO.FS.readFile lratPath
      let t0 ← IO.monoMsNow
      let ok := checkBatch U.L.I d.toNat! (descsU true U.L.I) U.L.cuts U.cubes lrat
      let t1 ← IO.monoMsNow
      IO.println s!"checkBatch = {ok} in {t1 - t0} ms"
      return if ok then 0 else 1
  | _ => IO.eprintln "usage: engine emit CERT.json OUT.cnf | engine check CERT.json PROOF.lrat DEPTH | engine emitcube CERT.json OUT.cnf | engine checkcube CERT.json PROOF.lrat DEPTH"; return 2
