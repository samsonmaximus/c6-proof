#!/bin/sh
# rgz.sh: compress every certificate above 5 MB; keep the original until (1) the decompressed content is byte-identical and
# (2) for files above 20 MB, rverify.py has re-verified the certificate FROM THE COMPRESSED FILE with the same md5 of the uncompressed content.
SCR=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr
for f in $(find certs -name '*.json' -size +5M | sort); do
  m0=$(md5sum < $f | cut -d' ' -f1); sz=$(stat -c %s $f)
  gzip -9 -c $f > $f.gz || exit 1
  m1=$(gzip -dc $f.gz | md5sum | cut -d' ' -f1)
  [ "$m0" = "$m1" ] || { echo "MISMATCH $f"; rm -f $f.gz; continue; }
  if [ $sz -gt 20000000 ]; then
    nice -n 10 timeout 1190 python3 rverify.py $f.gz $SCR --log=$SCR/rv_gz.jsonl > $SCR/rgz_last.out 2>&1
    ok=$(python3 -c "
import json,sys
r=json.loads(open('$SCR/rgz_last.out').read().strip().split('\n')[-1])
print('OK' if r['cert_md5']=='$m0' and r['result']=='s UNSATISFIABLE' and r['check']=='s VERIFIED' and r['header_ok'] else 'FAIL')")
    [ "$ok" = "OK" ] || { echo "NOT VERIFIED FROM GZ $f (original kept)"; continue; }
    echo "$f md5 $m0 size $sz -> $(stat -c %s $f.gz) : byte-identical, re-verified from .gz (UNSAT, DRAT VERIFIED); original removed"
  else
    echo "$f md5 $m0 size $sz -> $(stat -c %s $f.gz) : byte-identical; original removed"
  fi
  rm $f
done
