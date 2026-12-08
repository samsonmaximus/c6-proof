#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2a.log
for c in s8_X_grow_32 s8_Y_grow_21; do timeout 2400 nice -n 10 python3 tqverify.py certs/$c.json $S/ver >> $S/r2a_verify.out 2>&1; done
echo verify_done >> $S/r2a.log
for c in s8_X_grow_32 s8_Y_grow_21; do timeout 1500 nice -n 10 python3 cutsem_lp.py certs/$c.json 300 >> cutsem_lp_r2.out 2>&1; done
echo cutsem_done >> $S/r2a.log
timeout 1300 nice -n 10 python3 diag_cover.py s23 '1111../111.../1.1.../1..1../....1./.....1' 600 > $S/diag_s23.log 2>&1
echo s23_done >> $S/r2a.log
