#!/bin/bash
# make_lrat.sh CERT.json NAME
#
# Produces lean/.lake/m1/NAME.lrat : an LRAT refutation of the clause set that the Lean engine
# (Erdos811.Engine.clauseSet, printed by `lake exe engine emit`) defines for the certificate file.
# Steps: Lean writes the DIMACS file; CaDiCaL refutes it with a DRAT proof; drat-trim converts the
# proof to LRAT; lrat_renumber.py renumbers the clause identifiers for the checker of Lean core.
# Nothing produced here is trusted: the Lean checker verifies the result.
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
SOLVERS="${SOLVERS:-$HERE/../solvers}"
OUT="${OUT:-$HERE/.lake/m1}"
mkdir -p "$OUT"
CERT="$1"; NAME="$2"
"$HERE/.lake/build/bin/engine" emit "$CERT" "$OUT/$NAME.cnf"
N=$(head -1 "$OUT/$NAME.cnf" | awk '{print $4}')
nice -n 10 "$SOLVERS/cadical/build/cadical" -q "$OUT/$NAME.cnf" "$OUT/$NAME.drat" || true
nice -n 10 "$SOLVERS/drat-trim/drat-trim" "$OUT/$NAME.cnf" "$OUT/$NAME.drat" -L "$OUT/$NAME.raw.lrat" | grep "s VERIFIED"
if [ -s "$OUT/$NAME.raw.lrat" ]; then
  python3 "$HERE/scripts/lrat_renumber.py" "$N" "$OUT/$NAME.raw.lrat" "$OUT/$NAME.lrat"
else
  # drat-trim writes nothing when unit propagation alone refutes the formula
  python3 "$HERE/scripts/lrat_trivial.py" "$OUT/$NAME.cnf" "$OUT/$NAME.lrat"
fi
rm -f "$OUT/$NAME.drat" "$OUT/$NAME.raw.lrat"
ls -la "$OUT/$NAME.cnf" "$OUT/$NAME.lrat"
