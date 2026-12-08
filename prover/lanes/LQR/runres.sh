#!/bin/sh
# runres.sh IDX d c2 MAXINV [extra args]: growth with checkpoint/resume; at most MAXINV invocations of <= 20 min each
i=0
while [ $i -lt $4 ]; do
  i=$((i+1))
  nice -n 10 timeout 1195 python3 rgrowsum.py $1 $2 $3 1120 scheme=diag resume quiet $5 $6 > /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/res_$1_$2$3.out 2>&1
  grep -q '"result": "UNKNOWN"' /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/res_$1_$2$3.out || break
done
