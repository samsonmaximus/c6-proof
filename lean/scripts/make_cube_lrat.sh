#!/bin/bash
# make_cube_lrat.sh CERT.json NAME
#
# For a certificate of universal instances (format of prover/lanes/LQC/cqverify.py: base cuts,
# clause descriptors, cubes) produces lean/.lake/m2/NAME.lrat : an LRAT refutation of the clause
# set that the Lean engine (Erdos811.Engine.ULoaded.dimacs, printed by `engine emitcube`) defines
# for the certificate and its batch of cubes.  Nothing produced here is trusted.
# Prints the times of the steps (seconds) on the line starting with TIMES.
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
SOLVERS="${SOLVERS:-$HERE/../solvers}"
OUT="${OUT:-$HERE/.lake/m2}"
TMO="${TMO:-3000}"
mkdir -p "$OUT"
CERT="$1"; NAME="$2"
t0=$(date +%s.%N)
nice -n 10 "$HERE/.lake/build/bin/engine" emitcube "$CERT" "$OUT/$NAME.cnf"
t1=$(date +%s.%N)
N=$(grep -m1 '^p cnf' "$OUT/$NAME.cnf" | awk '{print $4}')
nice -n 10 timeout "$TMO" "$SOLVERS/cadical/build/cadical" -q "$OUT/$NAME.cnf" "$OUT/$NAME.drat" || true
t2=$(date +%s.%N)
nice -n 10 timeout "$TMO" "$SOLVERS/drat-trim/drat-trim" "$OUT/$NAME.cnf" "$OUT/$NAME.drat" -L "$OUT/$NAME.raw.lrat" -t "$TMO" | grep "s VERIFIED"
t3=$(date +%s.%N)
DRAT=$(stat -c %s "$OUT/$NAME.drat")
if [ -s "$OUT/$NAME.raw.lrat" ]; then
  python3 "$HERE/scripts/lrat_renumber.py" "$N" "$OUT/$NAME.raw.lrat" "$OUT/$NAME.lrat"
else
  python3 "$HERE/scripts/lrat_trivial.py" "$OUT/$NAME.cnf" "$OUT/$NAME.lrat"
fi
t4=$(date +%s.%N)
rm -f "$OUT/$NAME.drat" "$OUT/$NAME.raw.lrat"
echo "TIMES $NAME emit $(echo "$t1 - $t0" | bc) cadical $(echo "$t2 - $t1" | bc) drat-trim $(echo "$t3 - $t2" | bc) renumber $(echo "$t4 - $t3" | bc) clauses $N drat_bytes $DRAT lrat_bytes $(stat -c %s "$OUT/$NAME.lrat") cnf_bytes $(stat -c %s "$OUT/$NAME.cnf")"
