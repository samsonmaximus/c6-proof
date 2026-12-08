#!/bin/sh
nice -n 10 timeout 900 python3 rscan3.py 2001 act:0,3 40 fam=L1 sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2001 act:0,3 20 fam=gac sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2001 act:0,3 20 fam=offgc sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2001 act:0,3 40 fam=full sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2001 act:0,3 30 fam=diag sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
