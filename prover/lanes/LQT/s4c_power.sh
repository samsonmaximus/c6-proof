#!/bin/bash
# s4c_power.sh DESIGN n-tuples...   (tot = 1000)
cd /home/user/erdos811-workspace/prover/lanes/LQT
design=$1; shift
for n in "$@"; do
  D=$(python3 s4c.py $n 1000)
  timeout 3000 nice -n 10 python3 power.py S4c '11111./11..../1.1.../1..1../1...1./.....1' "$D" 1000 $design 64 >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/s4c_power_$design.log 2>&1
done
echo done >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/s4c_power_$design.log
