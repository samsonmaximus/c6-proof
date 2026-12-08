#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/near.log
while read name rows; do
  timeout 1500 nice -n 10 python3 near_tri.py $name "$rows" 60 20 5 10 15 20 25 30 40 50 >> $S/near.log 2>&1
done <<'L'
s27 1.11../.111../.11.../1..1../....11/....11
s34 1111../1111../1111../1..1../....11/....11
s8 11.1../111.../.11.../1..1../....1./.....1
s23 1111../111.../1.1.../1..1../....1./.....1
s55 11.11./111.../.11.../1..1../1...1./.....1
J3J3_03_30 1111../111.../111.../1..111/...111/...111
s30 11...1/11..1./..11../..11../.1..1./1....1
L
echo near_done >> $S/near.log
./run_power.sh
