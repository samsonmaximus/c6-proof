#!/bin/sh
# round 3: (a,a)->c with conditional words on the pinned rows only, inside the open regions of 1055 and the star
nice -n 10 timeout 500 python3 rscan3.py 1055 act:1,2 15 fam=pin1 sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 500 python3 rscan3.py 1055 act:2,3 15 fam=pin1 sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 500 python3 rscan3.py 1055 act:3,4 15 fam=pin1 sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 500 python3 rscan3.py 2004 act:1,2 15 fam=pin1 sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
