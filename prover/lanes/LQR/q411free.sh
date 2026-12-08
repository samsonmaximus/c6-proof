#!/bin/sh
# round 3: hypothesis-free 4-node trees on the {4,1,1} classes with two pinned colours
for i in 100000 100001 100002 100003 100010 100011 100012 100017 100019 100023 100053; do nice -n 10 timeout 280 python3 rscan3.py $i free 12 fam=pin sym first export >> /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/scan3.out 2>&1; done
