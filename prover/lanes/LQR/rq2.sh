#!/bin/sh
# rq2.sh (L-QR round 2): ONE job at a time.  Jobs are the lines of queue2.txt, executed in order (each line under its own timeouts);
# new lines may be appended while it runs.  Stops when the file queue2.stop exists and the current job has ended.
SCR=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr
touch queue2.txt; [ -f $SCR/queue2.pos ] || echo 0 > $SCR/queue2.pos
while [ ! -f queue2.stop ]; do
  pos=$(cat $SCR/queue2.pos); n=$(grep -c '' queue2.txt)
  if [ $pos -lt $n ]; then
    line=$(sed -n "$((pos+1))p" queue2.txt); echo "$(date +%H:%M:%S) START $line" >> $SCR/queue2.log
    sh -c "$line" >> $SCR/queue2.out 2>&1
    echo "$(date +%H:%M:%S) END rc=$? $line" >> $SCR/queue2.log; echo $((pos+1)) > $SCR/queue2.pos
  else sleep 5; fi
done
