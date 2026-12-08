#!/bin/bash
# runq.sh NAME : run the commands appended to $SCR/queue_NAME.txt one after the other (one heavy process per queue).
SCR=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd
Q=$SCR/queue_$1.txt; touch $Q; n=0
cd /home/user/erdos811-workspace/prover/lanes/LQD
while true; do
  tot=$(wc -l < $Q)
  if [ "$n" -lt "$tot" ]; then
    n=$((n+1)); cmd=$(sed -n "${n}p" $Q)
    [ "$cmd" = "STOP" ] && exit 0
    echo "[$(date +%H:%M:%S)] START $cmd" >> $SCR/queue_$1.log
    nice -n 10 bash -c "$cmd"
    echo "[$(date +%H:%M:%S)] END   $cmd" >> $SCR/queue_$1.log
  else sleep 3; fi
done
