/-
`qadump`: writes the formulas that Lean checks as DIMACS files, for the external solver (lane L-LEAN-QA).
  qadump fb B OUT        B = 0 (base (012)(345)) or 1 (base (012345))
  qadump piece K OUT     K < 333
  qadump stats           clause counts of all 335 formulas (JSON lines)
Untrusted: Lean checks the LRAT proofs against the clause lists themselves, not against these files.
-/
import Erdos811.QA.Pieces
import Erdos811.QA.RecData

open Erdos811.QA

def writeDimacs (cls : List (List Int)) (out : String) : IO Unit := do
  IO.FS.withFile out .write fun h => do
    h.putStr s!"p cnf {maxVar cls} {cls.length}\n"
    let mut buf := ""
    let mut n := 0
    for c in cls do
      buf := (c.foldl (fun s i => s ++ toString i ++ " ") buf) ++ "0\n"
      n := n + 1
      if n % 20000 == 0 then
        h.putStr buf; buf := ""
    h.putStr buf

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fb", b, out] => writeDimacs (fbCl b.toNat!) out; return 0
  | ["piece", k, out] => writeDimacs (pieceCl recData k.toNat!) out; return 0
  | ["stats"] =>
    for k in List.range 333 do
      let c := pieceCl recData k
      IO.println s!"\{\"piece\": {k}, \"clauses\": {c.length}, \"records\": {(pieceRecs recData k).length}}"
    return 0
  | _ => IO.eprintln "usage: qadump fb B OUT | piece K OUT | stats"; return 1
