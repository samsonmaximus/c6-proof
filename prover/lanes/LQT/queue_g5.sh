#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
run() { timeout $(( $1 + 400 )) nice -n 10 python3 fam_sets.py $1 F "$2" "$3" >> $S/grid.log 2>&1; }
while pgrep -f queue_g4.sh > /dev/null; do sleep 10; done
run 500 'C*,P*2,A1*2' '1;1,2,2,2'; run 600 'C*,P*2,A1*2' '1;1,1,1,5'; run 500 'C*,P*2,A2*2' '1;1,2,2,2'
echo G_done >> $S/grid_markers.log
