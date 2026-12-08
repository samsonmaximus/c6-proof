#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2c.log
while pgrep -f "diag_cover.py s55" > /dev/null; do sleep 10; done
echo s55_done >> $S/r2c.log
# word-level cross-checks of the support-8 certificates (L-QD's encoder), N = 36 and N = 48
timeout 1300 nice -n 10 python3 val_wl.py certs/s8_X_grow_32.json 500 '1,4,0,1,0,0/4,1,1,0,0,0/0,1,5,0,0,0/1,0,0,5,0,0/0,0,0,0,6,0/0,0,0,0,0,6' '3,2,0,1,0,0/2,3,1,0,0,0/0,1,5,0,0,0/1,0,0,5,0,0/0,0,0,0,6,0/0,0,0,0,0,6' >> $S/wl_s8.out 2>&1
timeout 1300 nice -n 10 python3 val_wl.py certs/s8_Y_grow_21.json 500 '2,1,0,3,0,0/1,4,1,0,0,0/0,1,5,0,0,0/3,0,0,3,0,0/0,0,0,0,6,0/0,0,0,0,0,6' '1,1,0,1,0,0/1,2,0,0,0,0/0,0,3,0,0,0/1,0,0,2,0,0/0,0,0,0,3,0/0,0,0,0,0,3' >> $S/wl_s8.out 2>&1
echo wl_done >> $S/r2c.log
for c in s23_diag_10 s23_diag_30 s23_diag_21 s23_diag_31; do timeout 2400 nice -n 10 python3 tqverify.py certs/$c.json $S/ver >> $S/r2c_verify.out 2>&1; done
echo s23_verify_done >> $S/r2c.log
for f in certs/s55_diag_*.json; do timeout 2400 nice -n 10 python3 tqverify.py $f $S/ver >> $S/r2c_verify.out 2>&1; done
echo s55_verify_done >> $S/r2c.log
timeout 4800 nice -n 10 python3 diag_cover.py S4c '11111./11..../1.1.../1..1../1...1./.....1' 1100 > $S/diag_S4c.log 2>&1
echo S4c_done >> $S/r2c.log
