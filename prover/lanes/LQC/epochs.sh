#!/bin/bash
# epochs.sh (L-QC): tail of the cover in short runs ("epochs") with a FRESH cut pool each, so that every epoch is certified in
# seconds (the certification cost grows with the pool: 1.8 s per cube for the long run ab20, 0.2 s per cube for a fresh pool).
#   ./epochs.sh SLOT FIRST LAST CPU_BUDGET_PER_EPOCH        e.g.  ./epochs.sh A 1 3 400  (and in a second shell: ./epochs.sh B 1 3 400)
# Epoch tag epSLOT_k: random order over the classes of shape {6} (seed from the tag), classes inside a cube of ANY earlier run are
# skipped (MERGE), then certify.py on the epoch.  Resumable: finished epochs are skipped.
cd "$(dirname "$0")"
SC=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc
ALL=small,ab20,six2,fs,unk,opensample
for s in A B C D E F G H; do for k in $(seq 1 40); do ALL=$ALL,ep${s}_$k; done; done
for k in $(seq $2 $3); do
  tag=ep$1_$k
  if grep -q "\"tag\": \"$tag\"" results_cert.jsonl 2>/dev/null; then continue; fi
  seed=$(( 1000 + 100 * $(printf '%d' "'$1") + k ))
  MERGE=$ALL BOOST=20 nice -n 10 python3 cover.py $tag six $4 60 $seed > $SC/$tag.log 2>&1
  nice -n 10 python3 certify.py $tag 250 > $SC/certify_$tag.log 2>&1
done
