#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2e.log; mkdir -p $S/rver
for c in s8_X_grow_32 s8_Y_grow_21 s23_diag_21 s23_diag_31 s23_diag_10 s23_diag_30; do timeout 1500 nice -n 10 python3 /home/user/erdos811-workspace/prover/lanes/LQR/rverify.py certs/$c.json $S/rver --timeout=1100 --log=/home/user/erdos811-workspace/prover/lanes/LQT/rverify_qt.jsonl >> $S/rver.out 2>&1; done
echo rver_done >> $S/r2e.log
for c in s23_diag_21 s23_diag_31; do timeout 900 nice -n 10 python3 cutsem_lp.py certs/$c.json 150 7 >> $S/cutsem_s23.out 2>&1; done
timeout 900 nice -n 10 python3 val_wl.py certs/s23_diag_21.json 300 '1,2,1,2,0,0/1,4,1,0,0,0/2,0,4,0,0,0/2,0,0,4,0,0/0,0,0,0,6,0/0,0,0,0,0,6' > $S/wl_s23.out 2>&1
timeout 900 nice -n 10 python3 val_wl.py certs/s23_diag_31.json 300 '1,2,1,2,0,0/1,4,1,0,0,0/2,0,4,0,0,0/2,0,0,4,0,0/0,0,0,0,6,0/0,0,0,0,0,6' '2,2,1,1,0,0/1,4,1,0,0,0/2,0,4,0,0,0/1,0,0,5,0,0/0,0,0,0,6,0/0,0,0,0,0,6' >> $S/wl_s23.out 2>&1
echo ctrl_done >> $S/r2e.log
timeout 1200 nice -n 10 python3 diag_cover.py s55 '11.11./111.../.11.../1..1../1...1./.....1' 900 only=4,3 > $S/diag_s55_43.log 2>&1
echo s55_43_done >> $S/r2e.log
timeout 300 nice -n 10 python3 diag_cover.py S4c '11111./11..../1.1.../1..1../1...1./.....1' 200 only=1,0 > $S/diag_S4c.log 2>&1
timeout 1200 nice -n 10 python3 diag_cover.py S4c '11111./11..../1.1.../1..1../1...1./.....1' 900 only=2,1 >> $S/diag_S4c.log 2>&1
echo S4c_done >> $S/r2e.log
timeout 1800 nice -n 10 python3 diag_cover.py s55 '11.11./111.../.11.../1..1../1...1./.....1' 1500 only=3,2 > $S/diag_s55_32.log 2>&1
echo s55_32_done >> $S/r2e.log
