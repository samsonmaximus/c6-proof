#!/bin/sh
# rvalq2.sh (L-QR round 2): word-level validation of the round-2 certificates of record (one solver process at a time).
SCR=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr
for c in "$@"; do nice -n 10 timeout 400 python3 rval.py certs/$c 2 120 12,16 >> $SCR/rvalq2.log 2>&1; done
