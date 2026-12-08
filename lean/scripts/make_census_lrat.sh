#!/bin/sh
# Regenerates lean/.lake/census/phi_gen.r.lrat, the LRAT proof that `Erdos811/Census/GenUnsat.lean`
# includes (`include_str`; the build of that module, and of everything that imports it, fails
# without the file).  About 1 minute: writes `Erdos811.Census.genClauses` as DIMACS
# (scripts/census_dump_cnf.lean), runs CaDiCaL and drat-trim -L, renumbers.  Nothing produced here
# is trusted: the LRAT checker of Lean core checks the proof against the clauses Lean generates.
# Needs the module Erdos811.Census.Gen built (`lake build Erdos811.Census.Gen`).
# Merged from lean_q/scripts/make_lrat_gen.sh.  Expected md5 (29 Nov 2026):
#   phi_gen.cnf 39591a6ce9140b133c5178f5c659f9db, phi_gen.r.lrat 6217c72b4d08743e5a140355b124770b
set -e
Q=$(cd "$(dirname "$0")/.." && pwd); W=$Q/../solvers; D=$Q/.lake/census; mkdir -p $D
cd $Q
lake env lean --run scripts/census_dump_cnf.lean $D/phi_gen.cnf
N=$(awk '$1=="p"{print $4; exit}' $D/phi_gen.cnf)
nice -n 10 timeout 3000 $W/cadical/build/cadical -q $D/phi_gen.cnf $D/phi_gen.drat || true
nice -n 10 timeout 3000 $W/drat-trim/drat-trim $D/phi_gen.cnf $D/phi_gen.drat -L $D/phi_gen.lrat | tail -2
python3 $Q/scripts/lrat_renumber.py $N $D/phi_gen.lrat $D/phi_gen.r.lrat
rm -f $D/phi_gen.drat $D/phi_gen.lrat
md5sum $D/phi_gen.cnf $D/phi_gen.r.lrat
