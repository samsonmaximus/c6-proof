/-
`lake exe ppcube`: the untrusted tools of the P′ pipeline.
* `ppcube enum` : evaluates `enumCheck` (Lemma 8.1) compiled, with statistics;
* `ppcube emit K BODY DESC` : writes the full clause set of record `K` of `reps` (without the DIMACS
  header) to `BODY` and one descriptor per clause to `DESC`; prints `NVARS NCLAUSES`.
-/
import Erdos811.Pprime.Emit
import Erdos811.Pprime.Enum

open Erdos811.Pp

def main (args : List String) : IO UInt32 := do
  match args with
  | ["enum"] =>
    let t0 ← IO.monoMsNow
    let ok := enumCheck ()
    let t1 ← IO.monoMsNow
    IO.println s!"enumCheck = {ok} in {t1 - t0} ms"
    IO.println s!"stats (support count per csB, with repetitions over masks) = {enumStats ()}"
    return if ok then 0 else 1
  | ["emit", k, body, desc] =>
    match k.toNat? with
    | some k =>
      match reps[k]? with
      | some cd =>
        let (nv, nc) ← emitCube cd body desc
        IO.println s!"{nv} {nc}"
        return 0
      | none => IO.eprintln "no such record"; return 2
    | none => IO.eprintln "bad record number"; return 2
  | _ =>
    IO.eprintln "usage: ppcube enum | ppcube emit K BODY DESC"
    return 2
