#!/bin/bash
# (Moved from lean_p/scripts/ by lane L-LEAN-MERGE; paths now relative to lean/, scripts in lean/scripts/pp/.)
# run_all.sh [FIRST LAST] : make_cert.sh for every record not yet done (records with data/pp/rK.lrat are skipped).
# Waits while less than 5 GB of memory is available.
LP="$(cd "$(dirname "$0")/../.." && pwd)"     # lean/ (repo-relative)
F=${1:-0}; L=${2:-170}
for K in $(seq $F $L); do
  [ -s $LP/data/pp/r$K.lrat ] && continue
  until [ $(free -g | awk '/^Mem/ {print $7}') -ge 5 ]; do sleep 30; done
  nice -n 10 taskset -c 0,1 $LP/scripts/pp/make_cert.sh $K || echo "{\"rec\": $K, \"error\": true}" >> $LP/data/pp/measure.jsonl
done
