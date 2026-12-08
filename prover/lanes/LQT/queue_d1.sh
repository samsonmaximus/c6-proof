#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/d1.log
for al in "1 2" "2 1" "1 3" "3 1" "2 3" "3 2" "1 4" "4 1" "2 4" "4 2" "3 4" "4 3"; do timeout 260 nice -n 10 python3 dich.py 150 g1 $al hand >> $S/d1.log 2>&1; done
echo g1_done >> $S/d1.log
for am in "1 2" "2 1" "1 3" "3 1" "2 3" "3 2" "1 4" "4 1" "2 4" "4 2" "3 4" "4 3"; do timeout 100 nice -n 10 python3 dich.py 60 am $am >> $S/d1.log 2>&1; done
echo am_done >> $S/d1.log
