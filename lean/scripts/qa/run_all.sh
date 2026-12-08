#!/bin/sh
# run_all.sh SCRATCH PART NPARTS : the certificate pipeline for the formulas with number = PART mod NPARTS
# (formulas: fb0, fb1, p0 .. p332).  For each: `qadump` writes the clause list that Lean checks as DIMACS,
# make_lrat.sh refutes and checks it (CaDiCaL, drat-trim -L, renumbering, binary LRAT), deflate.py writes
# data/qa/lrat/NAME.z; the measurements are appended to SCRATCH/pipeline.jsonl.  Large files are deleted.
# Deterministic: a rerun gives the same files (md5s in data/qa/lrat/MD5SUMS).  Untrusted.
set -e
S=$1; P=$2; NP=$3; Q=$(cd "$(dirname "$0")/../.." && pwd); mkdir -p $S $Q/data/qa/lrat
i=0
for N in fb0 fb1 $(seq -f 'p%g' 0 332); do
  if [ $((i % NP)) -eq $P ] && [ ! -f $Q/data/qa/lrat/$N.z ]; then
    case $N in fb*) $Q/.lake/build/bin/qadump fb ${N#fb} $S/$N.cnf ;; p*) $Q/.lake/build/bin/qadump piece ${N#p} $S/$N.cnf ;; esac
    $Q/scripts/qa/make_lrat.sh $N $S/$N.cnf $S > /dev/null
    python3 $Q/scripts/qa/deflate.py $S/$N.n.blrat $Q/data/qa/lrat/$N.z.tmp && mv $Q/data/qa/lrat/$N.z.tmp $Q/data/qa/lrat/$N.z
    python3 -c "import json,sys; r=json.load(open('$S/$N.json')); r['z_bytes']=$(stat -c %s $Q/data/qa/lrat/$N.z); print(json.dumps(r))" >> $S/pipeline.jsonl
    rm -f $S/$N.cnf $S/$N.n.lrat $S/$N.n.blrat $S/$N.blrat.txt $S/$N.cad $S/$N.dt $S/$N.json
  fi
  i=$((i + 1))
done
