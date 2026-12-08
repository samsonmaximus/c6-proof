#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
: > $S/vsmall.out; : > $S/vsmall_r.out
for f in certs/s8_small_32_none.json certs/s*_small_*_diag.json; do
  timeout 600 nice -n 10 python3 tqverify.py $f $S/ver >> $S/vsmall.out 2>&1
  timeout 600 nice -n 10 python3 /home/user/erdos811-workspace/prover/lanes/LQR/rverify.py $f $S/rver --timeout=400 --log=/home/user/erdos811-workspace/prover/lanes/LQT/rverify_small.jsonl >> $S/vsmall_r.out 2>&1
done
echo vsmall_done >> $S/vsmall.out
