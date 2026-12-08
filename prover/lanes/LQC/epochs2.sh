#!/bin/bash
# epochs2.sh (L-QC, round 3): as epochs.sh, but the MERGE list is rebuilt before every epoch from the runs that exist (all
# depth-1 runs, all epochs of all slots, and the certified depth-2 runs), and the slot stops when nothing is left.
#   ./epochs2.sh SLOT FIRST LAST CPU_BUDGET_PER_EPOCH
# Waits first until no cover.py of this slot is running (hand-over from epochs.sh).
cd "$(dirname "$0")"
SC=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc
until ! pgrep -f "cover.py ep$1_" > /dev/null; do sleep 10; done
for k in $(seq $2 $3); do
  tag=ep$1_$k
  if grep -q "\"tag\": \"$tag\"" results_cert.jsonl 2>/dev/null; then continue; fi
  ALL=small,ab20,six2,fs,unk,opensample,unk2,rgtest,rg,rgl,s6,s7,s8,rg3,$(ls -d state_ep* | sed 's/state_//' | paste -sd,)
  seed=$(( 1000 + 100 * $(printf '%d' "'$1") + k ))
  MERGE=$ALL BOOST=20 nice -n 10 python3 cover.py $tag six $4 60 $seed > $SC/$tag.log 2>&1
  nice -n 10 python3 certify.py $tag 250 > $SC/certify_$tag.log 2>&1
  if tail -1 $SC/$tag.log | grep -q "supports processed 0 "; then echo "slot $1: nothing left at epoch $k" >> $SC/epochs2_$1.log; break; fi
done
echo "slot $1 finished $(date -u)" >> $SC/epochs2_$1.log
