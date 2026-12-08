#!/bin/sh
# round 3: the star with centre in the sorted region D(1,1) >= D(2,2) >= D(3,3) >= D(4,4) (leaves sorted; all of D-space up to the S4 symmetry of the leaves)
nice -n 10 timeout 60 python3 rscan3.py 2004 free 10 xh='11<=00' firsts='00>1' l2=none export >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2004 ord:1234 12 fam=gc sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
nice -n 10 timeout 900 python3 rscan3.py 2004 ord:1234 12 fam=pin1 sym first export resume >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1
