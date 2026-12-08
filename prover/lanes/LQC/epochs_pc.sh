#!/bin/bash
# epochs_pc.sh (lead, 28 Nov 2026): the bulk cover of class (b) on another machine. One call = one worker slot.
#   ./epochs_pc.sh SLOT FIRST LAST CPU_BUDGET_PER_EPOCH
# SLOT is one capital letter that no other worker uses (the cloud container used A and B; use C, D, E, ...).
# Environment: LQC_SC = scratch directory (logs, temporary certificates and proofs; created if missing),
#              CADICAL, DRATTRIM = paths of the two binaries.
# Each epoch is one run ep<SLOT>_<k> of cover.py (depth-1 universal engine on the classes of shape {6} that no run has
# covered yet), followed by certify.py (every clause re-derived by cqverify.py, CaDiCaL proof, drat-trim).
# Before every epoch the list of all runs present in this directory is rebuilt, so workers skip what others have covered.
# The slot stops when an epoch finds nothing left to process.
cd "$(dirname "$0")"
: "${LQC_SC:?set LQC_SC to a scratch directory}"; : "${CADICAL:?set CADICAL}"; : "${DRATTRIM:?set DRATTRIM}"
mkdir -p "$LQC_SC"; SC="${LQC_SC%/}"
for k in $(seq $2 $3); do
  tag=ep$1_$k
  if grep -q "\"tag\": \"$tag\"" results_cert.jsonl 2>/dev/null; then continue; fi
  ALL=small,ab20,six2,fs,unk,opensample,unk2,rgtest,rg,rgl,s6,s7,s8,rg3,$(ls -d state_ep* | sed 's/state_//' | paste -sd,)
  seed=$(( 1000 + 100 * $(printf '%d' "'$1") + k ))
  MERGE=$ALL BOOST=20 nice -n 10 python3 cover.py $tag six $4 60 $seed > $SC/$tag.log 2>&1
  nice -n 10 python3 certify.py $tag 250 > $SC/certify_$tag.log 2>&1
  if tail -1 $SC/$tag.log | grep -q "supports processed 0 "; then echo "slot $1: nothing left at epoch $k" >> $SC/epochs_pc_$1.log; break; fi
done
echo "slot $1 finished $(date -u)" >> $SC/epochs_pc_$1.log
