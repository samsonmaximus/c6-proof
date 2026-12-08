/- Prints the statement-level checks that need no generated proof files.
   Run from `lean/`:  lake env lean scripts/print_axioms.lean -/
import Erdos811.Statement
import Erdos811.Nonvacuous

#check @Erdos811.erdos811_C6            -- the target statement (stub in Statement.lean)
#check @Erdos811.exists_balanced_iff    -- balanced colourings of K_{6d+1} exist iff d is even
#check @Erdos811.hypothesis_satisfiable -- so the hypothesis holds for infinitely many d
#print axioms Erdos811.exists_balanced_iff
#print axioms Erdos811.hypothesis_satisfiable
#print axioms Erdos811.χ13_hasRainbowC6
