#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2b.log
timeout 5400 nice -n 10 python3 diag_cover.py s55 '11.11./111.../.11.../1..1../1...1./.....1' 700 > $S/diag_s55.log 2>&1
echo s55_done >> $S/r2b.log
for c in s23_diag_10 s23_diag_30 s23_diag_21 s23_diag_31; do timeout 2400 nice -n 10 python3 tqverify.py certs/$c.json $S/ver >> $S/r2b_verify.out 2>&1; done
echo s23_verify_done >> $S/r2b.log
timeout 4800 nice -n 10 python3 diag_cover.py S4c '11111./11..../1.1.../1..1../1...1./.....1' 1100 > $S/diag_S4c.log 2>&1
echo S4c_done >> $S/r2b.log
