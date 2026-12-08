#!/bin/sh
# runres2.sh NAME MAXINV IDX d c2 [args...]: growth with checkpoint/resume (diag scheme), at most MAXINV invocations of <= 20 min each
name=$1; max=$2; shift; shift
out=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/res_$name.out
i=0
while [ $i -lt $max ]; do
  i=$((i+1))
  nice -n 10 timeout 1195 python3 rgrowsum.py "$1" "$2" "$3" 1120 scheme=diag resume quiet "$4" "$5" > $out 2>&1
  grep -q '^{"tag": "[^"]*", "result": "UNKNOWN"' $out || break
done
