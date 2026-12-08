#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2h.log; : > $S/small_cover.log
timeout 900 nice -n 10 python3 small_cover.py s8  '11.1../111.../.11.../1..1../....1./.....1' 90 >> $S/small_cover.log 2>&1
timeout 900 nice -n 10 python3 small_cover.py s23 '1111../111.../1.1.../1..1../....1./.....1' 90 >> $S/small_cover.log 2>&1
timeout 900 nice -n 10 python3 small_cover.py s21 '1.11../111.../.11.../1..1../....1./.....1' 90 >> $S/small_cover.log 2>&1
timeout 900 nice -n 10 python3 small_cover.py s16 '1111../11.1../111.../1..1../....1./.....1' 90 >> $S/small_cover.log 2>&1
timeout 900 nice -n 10 python3 small_cover.py s22 '1111../1111../111.../11.1../....1./.....1' 90 >> $S/small_cover.log 2>&1
timeout 900 nice -n 10 python3 small_cover.py s5  '1111../11..../1.1.../1..1../....1./.....1' 90 >> $S/small_cover.log 2>&1
echo small_done >> $S/r2h.log
