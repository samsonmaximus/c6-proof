#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
python3 - <<'P' > $S/dlist_rand.txt
import random, dgen, dq
T = {'s27': '1.11../.111../.11.../1..1../....11/....11', 'J3J3_03_30': '1111../111.../111.../1..111/...111/...111', 's8': '11.1../111.../.11.../1..1../....1./.....1'}
rnd = random.Random(2711)
for name, n in (('s27', 10), ('J3J3_03_30', 5), ('s8', 5)):
    S = dq.parse_S(T[name])
    for i in range(n):
        D, tot = dgen.rand(S, rnd, heavy=rnd.choice((1, 1, 2, 4, 8)), wmax=rnd.choice((2, 6, 20))); print('%s_rand%d' % (name, i), T[name], dgen.dstr(D), tot)
P
: > $S/power_rand.log
while read name rows D tot; do
  timeout 900 nice -n 10 python3 power2.py $name "$rows" "$D" $tot diag 16 15 >> $S/power_rand.log 2>&1
done < $S/dlist_rand.txt
echo done >> $S/power_rand.log
