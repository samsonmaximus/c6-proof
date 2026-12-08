#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2g.log
while pgrep -f "queue_r2[ef].sh" > /dev/null; do sleep 10; done
timeout 1000 nice -n 10 python3 s4c_diag_map.py 240 65,75 75,85 85,100 > $S/s4c_diag_map.log 2>&1
echo map_done >> $S/r2g.log
