#!/bin/bash
# open orbits of the region cover, with the extra hypothesis t <= 2 lam (1+1/50):  sfam_reg.sh MODE TL BUDGET cls:d,c2 ...
cd /home/user/erdos811-workspace/prover/lanes/LQT; MODE=$1; TL=$2; B=$3; shift 3
for x in "$@"; do c=${x%%:*}; P=${x##*:}
  R=$(python3 -c "import json; print([t['rows'] for t in json.load(open('targets.json')) if t['cls']==$c][0])")
  nice -n 10 python3 nscheme2.py c$c "$R" $TL mode=$MODE regions sym trees=none,ac first budget=$B only=$P hyp=tlo rtag=tlo | grep -E "CLOSING|already" | cut -c1-200
done
