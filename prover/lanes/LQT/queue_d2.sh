#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/d2.log
while pgrep -f queue_d1.sh > /dev/null; do sleep 10; done
for T in '2;1,1,1,1' '1;2,1,1,1' '1;1,1,1,2' '3;1,1,1,1' '2;2,1,1,1' '2;1,1,1,2' '1;1,2,2,2' '3;2,1,1,1' '1;2,2,2,2' '2;2,2,2,2'; do timeout 1100 nice -n 10 python3 fam_sets.py 700 F 'P*,A1*' "$T" >> $S/d2.log 2>&1; done
echo all_done >> $S/d2.log
