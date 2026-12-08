#!/bin/sh
# build_certs.sh PART NPARTS OUT.jsonl : build the certificate modules F0, F1, P000..P332 with number = PART mod
# NPARTS one at a time (one `lake build` each, so that at most NPARTS Lean processes run), appending
# {module, wall_s, cpu_s, maxrss_mb, olean_bytes, rc} to OUT.jsonl.
P=$1; NP=$2; O=$3; Q=$(cd "$(dirname "$0")/../.." && pwd); cd $Q; export PATH=$HOME/.elan/bin:$PATH
i=0
for M in F0 F1 $(seq -f 'P%03g' 0 332); do
  if [ $((i % NP)) -eq $P ]; then
    R=$(python3 scripts/qa/meas.py $M lake build Erdos811.QA.Cert.$M 2>&1 | tail -1)
    S=$(stat -c %s .lake/build/lib/lean/Erdos811/QA/Cert/$M.olean 2>/dev/null || echo 0)
    echo "$R" | python3 -c "import json,sys; r=json.loads(sys.stdin.read()); r['olean_bytes']=$S; print(json.dumps(r))" >> $O
  fi
  i=$((i + 1))
done
