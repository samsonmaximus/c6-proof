#!/bin/bash
# run_power.sh: power tables (design 'one', fixed D) for the targets.  Resumable (power2.jsonl is a cache).
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
S4='11111./11..../1.1.../1..1../1...1./.....1'
timeout 2400 nice -n 10 python3 power2.py S4c "$S4" "$(python3 s4c.py 125,125,125,125 1000)" 1000 all 32 20 >> $S/power2.log 2>&1
python3 - <<'P' > $S/dlist.txt
import random, dgen, dq
T = {'s8': '11.1../111.../.11.../1..1../....1./.....1', 's23': '1111../111.../1.1.../1..1../....1./.....1', 's55': '11.11./111.../.11.../1..1../1...1./.....1',
     'J3J3_03_30': '1111../111.../111.../1..111/...111/...111', 'S5': '.11111/11..../1.1.../1..1../1...1./1....1', 's30': '11...1/11..1./..11../..11../.1..1./1....1', 's27': '1.11../.111../.11.../1..1../....11/....11'}
rnd = random.Random(811)
for name, rows in T.items():
    S = dq.parse_S(rows); M = dgen.matchings(S); ident = tuple(range(6))
    def comb(w):
        D = {s: 0 for s in S}; tot = 0
        for p in M:
            x = w(p); tot += x
            for a in range(6): D[(a, p[a])] += x
        return D, tot
    for tag, w in (('central', lambda p: 1), ('agree10', lambda p: 10 * (len(M) - 1) if p == ident else 1), ('agree40', lambda p: 40 * (len(M) - 1) if p == ident else 1)):
        D, tot = comb(w); print(name + '_' + tag, rows, dgen.dstr(D), tot)
P
while read name rows D tot; do
  timeout 1500 nice -n 10 python3 power2.py $name "$rows" "$D" $tot diag 32 20 >> $S/power2.log 2>&1
done < $S/dlist.txt
echo done >> $S/power2.log
