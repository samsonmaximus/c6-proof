#!/bin/sh
# rq2.sh (L-QR round 2): ONE job at a time.  Jobs are the lines of queue3.txt, executed in order (each line under its own timeouts);
# new lines may be appended while it runs.  Stops when the file queue3.stop exists and the current job has ended.
SCR=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr
touch queue3.txt; [ -f $SCR/queue3.pos ] || echo 0 > $SCR/queue3.pos
while [ ! -f queue3.stop ]; do
  pos=$(cat $SCR/queue3.pos); n=$(grep -c '' queue3.txt)
  if [ $pos -lt $n ]; then
    line=$(sed -n "$((pos+1))p" queue3.txt); echo "$(date +%H:%M:%S) START $line" >> $SCR/queue3.log
    sh -c "$line" >> $SCR/queue3.out 2>&1
    echo "$(date +%H:%M:%S) END rc=$? $line" >> $SCR/queue3.log; echo $((pos+1)) > $SCR/queue3.pos
  else sleep 5; fi
done
