#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/r2d.log
timeout 1300 nice -n 10 python3 val_wl.py certs/s8_X_grow_32.json 500 '1,4,0,1,0,0/4,1,1,0,0,0/0,1,5,0,0,0/1,0,0,5,0,0/0,0,0,0,6,0/0,0,0,0,0,6' '3,2,0,1,0,0/2,3,1,0,0,0/0,1,5,0,0,0/1,0,0,5,0,0/0,0,0,0,6,0/0,0,0,0,0,6' > $S/wl_s8.out 2>&1
timeout 1300 nice -n 10 python3 val_wl.py certs/s8_Y_grow_21.json 500 '1,1,0,2,0,0/1,2,1,0,0,0/0,1,3,0,0,0/2,0,0,2,0,0/0,0,0,0,4,0/0,0,0,0,0,4' '2,1,0,3,0,0/1,4,1,0,0,0/0,1,5,0,0,0/3,0,0,3,0,0/0,0,0,0,6,0/0,0,0,0,0,6' >> $S/wl_s8.out 2>&1
echo wl_done >> $S/r2d.log
timeout 2400 nice -n 10 python3 tqcover.py certs/s8_all.cover.json $S/ver > $S/cover_s8.out 2>&1
echo s8_cover_done >> $S/r2d.log
timeout 2400 nice -n 10 python3 tqcover.py certs/s23_diag.cover.json $S/ver > $S/cover_s23.out 2>&1
echo s23_cover_done >> $S/r2d.log
timeout 600 nice -n 10 python3 tqcover.py certs/s55_diag.cover.json $S/ver > $S/cover_s55.out 2>&1
echo s55_cover_done >> $S/r2d.log
