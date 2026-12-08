/- `lake env lean --run scripts/census_dump_cnf.lean OUT.cnf`: writes `Erdos811.Census.genClauses`
(the class (b) completeness formula Φ_b, generated in Lean) as DIMACS.  Merged from
`lean_q/scripts/DumpCnf.lean`. -/
import Erdos811.Census.Gen

def main (args : List String) : IO Unit := do
  let out := args.headD ".lake/census/phi_gen.cnf"
  IO.FS.writeFile out Erdos811.Census.genDimacs
  IO.println s!"{out}: {Erdos811.Census.genClauses.length} clauses; cube clauses {Erdos811.Census.cubeCl.length}; nP {Erdos811.Census.nP}; nG {Erdos811.Census.nG}"
