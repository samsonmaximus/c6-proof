#!/bin/sh
# rxwlq.sh (L-QR round 2): at the feasible D of a tree that the engine could not refute in a region, word level for that tree and for the certified tree of the region.
SCR=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr
run() { nice -n 10 timeout 900 python3 rgrowwl.py "$@" >> $SCR/rxwl.log 2>&1; }
run 19 2,2,1 1,2 - 24 300 mult=2 cert=certs/r19_reg12_T15.json
run 10 1,1,0 0,1 - 24 300 mult=2 cert=certs/r10_reg01_T03.json
run 10 5,5,3 3,5 - 24 300 mult=2 cert=certs/r10_reg35_T34.json
run 4 3,3,4 3,4 - 24 300 mult=4 cert=certs/r4_reg34_T15.json
run 4 3,3,4 1,2 - 24 300 cert=certs/r4_reg12_T13.json.gz
run 8 4,4,0 4,5 - 24 300 cert=certs/r8_reg45_T42.json
