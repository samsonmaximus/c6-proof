#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/q5.log
for b in near_s27_d120 near_s34_d115 near_s30_d105 near_s8_d55 near_s23_d65 near_s55_d55 near_J3J3_03_30_d50; do
  timeout 1500 nice -n 10 python3 tqbundle.py certs/$b.bundle.json $S/ver >> $S/q5_near.out 2>&1
done
echo near_ver_done >> $S/q5.log
timeout 7000 nice -n 10 python3 tqcover.py certs/S4c_n_le_65.cover.json $S/ver > $S/cover_s4c_final.out 2>&1
echo cover_done >> $S/q5.log
timeout 900 nice -n 10 python3 val_verifier.py certs/S4c_one_n00_30.bundle.json > val_verifier.out 2>&1
echo valver_done >> $S/q5.log
./run_power.sh
echo power_done >> $S/q5.log
