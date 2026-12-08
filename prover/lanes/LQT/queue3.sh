#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/near2.log
while read name rows; do
  timeout 2400 nice -n 10 python3 near_tri.py $name "$rows" 120 30 50 75 100 125 150 200 250 300 400 600 >> $S/near2.log 2>&1
done <<'L'
s27 1.11../.111../.11.../1..1../....11/....11
s34 1111../1111../1111../1..1../....11/....11
s30 11...1/11..1./..11../..11../.1..1./1....1
s8 11.1../111.../.11.../1..1../....1./.....1
s23 1111../111.../1.1.../1..1../....1./.....1
s55 11.11./111.../.11.../1..1../1...1./.....1
J3J3_03_30 1111../111.../111.../1..111/...111/...111
L
echo near_done >> $S/near2.log
