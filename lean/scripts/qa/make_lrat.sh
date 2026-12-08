#!/bin/sh
# make_lrat.sh NAME CNF OUTDIR : CaDiCaL -> drat-trim -L -> lrat_pack.py -> lat1.py.  Writes OUTDIR/NAME.blrat.txt
# (the binary LRAT as latin-1 text, read by Lean) and appends one JSON line to OUTDIR/NAME.json.  Untrusted.
set -e
N=$1; C=$2; O=$3; W=$(cd "$(dirname "$0")/../../.." && pwd)/solvers; H=$(cd "$(dirname "$0")" && pwd)
T0=$(date +%s.%N)
timeout 1800 $W/cadical/build/cadical -q --no-binary $C $O/$N.drat > $O/$N.cad 2>&1 || true
grep -q '^s UNSATISFIABLE' $O/$N.cad
T1=$(date +%s.%N)
timeout 1800 $W/drat-trim/drat-trim $C $O/$N.drat -L $O/$N.lrat > $O/$N.dt 2>&1 || true
tr '\r' '\n' < $O/$N.dt | grep -q '^s VERIFIED'
T2=$(date +%s.%N)
NC=$(head -1 $C | awk '{print $4}')
P=$(python3 $H/lrat_pack.py $NC $O/$N.lrat $O/$N)
python3 $H/lat1.py $O/$N.n.blrat $O/$N.blrat.txt
echo "{\"name\": \"$N\", \"cnf_md5\": \"$(md5sum < $C | cut -c1-32)\", \"clauses\": $NC, \"solve_s\": $(echo "$T1 - $T0" | bc | xargs printf "%.3f"), \"drat_trim_s\": $(echo "$T2 - $T1" | bc | xargs printf "%.3f"), \"pack\": $P, \"n_lrat_md5\": \"$(md5sum < $O/$N.n.lrat | cut -c1-32)\", \"blrat_md5\": \"$(md5sum < $O/$N.n.blrat | cut -c1-32)\", \"blrat_txt_bytes\": $(stat -c %s $O/$N.blrat.txt)}" > $O/$N.json
rm -f $O/$N.drat $O/$N.lrat $O/$N.r.lrat
cat $O/$N.json
