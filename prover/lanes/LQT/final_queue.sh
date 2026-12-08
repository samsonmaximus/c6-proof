#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
mkdir -p $S/ver
: > $S/queue.log
timeout 7000 nice -n 10 python3 tqcover.py certs/S4c_n_le_65.cover.json $S/ver > $S/cover_s4c.out 2>&1
echo cover_done >> $S/queue.log
timeout 1500 nice -n 10 python3 val_wrong_s4c.py > val_wrong_s4c.out 2>&1
echo wrong_done >> $S/queue.log
for f in S4c_sub_n35_50_i2_55 S4c_sub_n50_60_i3_22 S4c_one_n34_35_i1_11 S4c_one_n34_35_i2_55 S4c_one_n34_35_i3_22; do timeout 1500 nice -n 10 python3 cutsem_lp.py certs/$f.json 300 >> cutsem_lp.out 2>&1; done
echo cutsem_done >> $S/queue.log
