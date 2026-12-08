#!/bin/sh
# round 3: the star with centre, region act:1,2 (the only non-empty one): further tree families
nice -n 10 timeout 900 python3 rscan3.py 2004 act:1,2 20 fam=gac sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2004 act:1,2 20 fam=offgc sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2004 act:1,2 25 fam=diag sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2004 act:1,2 30 fam=full sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
