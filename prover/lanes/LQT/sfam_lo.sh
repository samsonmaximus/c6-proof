#!/bin/bash
# region t <= 2 lam (1+1/50) for the open classes: row dichotomy (plain; with NS_MC=1 the mass-coverage variant, separate log and certificate directory)
# usage: sfam_lo.sh MODE MC(0|1) TL BUDGET cls...
cd /home/user/erdos811-workspace/prover/lanes/LQT; MODE=$1; M=$2; TL=$3; B=$4; shift 4
for c in "$@"; do
  R=$(python3 -c "import json; print([t['rows'] for t in json.load(open('targets.json')) if t['cls']==$c][0])")
  if [ "$M" = "1" ]; then export NS_MC=1 NS_LOG=$PWD/nscheme2_mc.jsonl NS_CERTS=$PWD/certs_sf; fi
  nice -n 10 python3 nscheme2.py c$c "$R" $TL mode=$MODE sym trees=none,ac first budget=$B hyp=tlo rtag=tlo | grep -E "CLOSING|already|C2 infeasible" | cut -c1-230
done
