#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2f.log
while pgrep -f queue_r2e.sh > /dev/null; do sleep 10; done
timeout 800 nice -n 10 python3 two_l1.py s55 '11.11./111.../.11.../1..1../1...1./.....1' 2 1 600 > $S/two_s55_21.log 2>&1
echo two_21_done >> $S/r2f.log
timeout 800 nice -n 10 python3 two_l1.py s55 '11.11./111.../.11.../1..1../1...1./.....1' 4 3 600 > $S/two_s55_43.log 2>&1
echo two_43_done >> $S/r2f.log
