#!/bin/sh
# round 3: word level at the feasible D of an instance that stayed FEASIBLE in a region, for that instance and for the certified tree of the region
run() { nice -n 10 timeout 700 python3 rwl3.py "$@" >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/rwl3.log 2>&1; }
run b1055_act12_22c1 24 300 cert=certs/b1055_act12_33c5g5.json
run b1055_act12_33c5 24 300 cert=certs/b1055_act12_33c5g5.json
run b1055_act23_L1 24 300 cert=certs/b1055_act23_44c2g5.json
run b1055_act34_L1 24 300 cert=certs/b1055_act34_22c3g5.json
run b2001_act03_00c3x 24 300 cert=certs/b2001_act03_11c2.json
run b2001_act01_33c4g4 24 300 cert=certs/b2001_act01_44c1g1.json
run b2001_act04_00c4g4 24 300 cert=certs/b2001_act04_11c4g4.json
run b2001_act14_00c4g4 24 300 mult=2 cert=certs/b2001_act14_11c4g4.json
