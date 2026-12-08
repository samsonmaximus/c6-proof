#!/bin/bash
# verify_p2.sh (L-QC): depth-2 kills of run_p2.py checked by lane L-QD's independent verifier (unchanged copy ext/dqverify.py,
# md5 9aeef528eb8b1854402a98e4fd914064): every cut and every automorphism image re-derived from integers, CaDiCaL + DRAT + drat-trim.
# Records: ext/results_dq.jsonl.   At most MAXN certificates per call (default 8), smallest files first; resumable.
SC=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/p2certs
cd "$(dirname "$0")"; n=0
for f in $(ls -S -r $SC/*.json); do
  b=$(basename $f)
  if grep -q "\"cert\": \"$b\"" ext/results_dq.jsonl 2>/dev/null; then continue; fi
  if [ $n -ge ${MAXN:-8} ]; then break; fi
  nice -n 10 timeout 900 python3 ext/dqverify.py $f $SC --timeout=600 | cut -c1-400
  rm -f $SC/${b%.json}.cnf $SC/${b%.json}.drat; n=$((n+1))
done
