#!/bin/sh
# round 3: word level at the feasible D of star instances that stayed FEASIBLE
run() { nice -n 10 timeout 260 python3 rwl3.py "$@" >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/rwl3.log 2>&1; }
run b2004_act12_33c0 12 150 mult=2
run b2004_act12_00c5x 12 150
run b2004_act12_L1 12 150 mult=2
