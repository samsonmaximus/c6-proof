#!/bin/bash
# all orbits of the region cover with t <= 2.04 lam for one class: sfam_regall.sh cls
cd /home/user/erdos811-workspace/prover/lanes/LQT; c=$1
R=$(python3 -c "import json; print([t['rows'] for t in json.load(open('targets.json')) if t['cls']==$c][0])")
nice -n 10 python3 nscheme2.py c$c "$R" 20 mode=diag regions sym trees=none,ac first budget=90 hyp=tlo rtag=tlo | grep -E "CLOSING" | cut -c1-110
