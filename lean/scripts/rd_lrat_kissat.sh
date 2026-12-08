#!/bin/bash
# rd_lrat_kissat.sh CERT.json NAME   (lane L-LEAN-RD)
# As make_lrat.sh, with kissat instead of CaDiCaL: for `starlem_12_12345c_both_hand_vcol` the
# CaDiCaL proof gives a 297 MB LRAT file, kissat (--no-binary) one of 95 MB.  Writes
# lean/.lake/rd/NAME.lrat.  Nothing produced here is trusted.
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
SOLVERS="${SOLVERS:-$HERE/../solvers}"
OUT="${OUT:-$HERE/.lake/rd}"
mkdir -p "$OUT"
CERT="$1"; NAME="$2"
"$HERE/.lake/build/bin/engine" emit "$CERT" "$OUT/$NAME.cnf"
N=$(head -1 "$OUT/$NAME.cnf" | awk '{print $4}')
nice -n 10 "$SOLVERS/kissat/build/kissat" -q --no-binary "$OUT/$NAME.cnf" "$OUT/$NAME.drat" || true
nice -n 10 "$SOLVERS/drat-trim/drat-trim" "$OUT/$NAME.cnf" "$OUT/$NAME.drat" -L "$OUT/$NAME.raw.lrat" | grep "s VERIFIED"
python3 "$HERE/scripts/lrat_renumber.py" "$N" "$OUT/$NAME.raw.lrat" "$OUT/$NAME.lrat"
rm -f "$OUT/$NAME.drat" "$OUT/$NAME.raw.lrat" "$OUT/$NAME.cnf"
ls -la "$OUT/$NAME.lrat"
