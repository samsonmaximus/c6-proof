#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/d3.log
for al in "1 2" "2 1" "1 3" "3 1" "2 3" "3 2"; do
  timeout 200 nice -n 10 python3 dich.py 120 g1 $al tree=ac lo=65 >> $S/d3.log 2>&1
  l=${al#* }; timeout 200 nice -n 10 python3 dich.py 120 g1 $al tree=leaf$l lo=65 >> $S/d3.log 2>&1
  timeout 200 nice -n 10 python3 dich.py 120 g1 $al tree=pin lo=65 >> $S/d3.log 2>&1
done
echo t_done >> $S/d3.log
