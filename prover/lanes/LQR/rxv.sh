#!/bin/sh
# rxv.sh (L-QR round 2): cross-check of certificates with L-QD's verifier dqverify.py (independent of rverify.py). One process at a time.
SCR=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr
mkdir -p $SCR/xv
for c in "$@"; do
  f=certs/$c
  case $c in *.gz) f=$SCR/xv/${c%.gz}; gzip -dc certs/$c > $f;; esac
  printf '%s ' "$c" >> $SCR/xv.log
  nice -n 10 timeout 1150 python3 dqverify.py $f $SCR/xv --timeout=900 2>&1 | tail -1 | cut -c1-700 >> $SCR/xv.log
  echo >> $SCR/xv.log
  case $c in *.gz) rm -f $f;; esac
done
