#!/bin/bash
# word-level controls (val_ns.py, 3 smallest tables, lam <= 7) for every closing pair of the hypothesis-free stage
cd /home/user/erdos811-workspace/prover/lanes/LQT
for f in $(python3 -c "
import json
seen=set()
for l in open('nscheme2.jsonl'):
    r=json.loads(l)
    if r.get('summary') and r['closing'] and r['region'] in ('free','frees') and r['name']!='s4c':
        for x in r['closing'][0]:
            if x not in seen: seen.add(x); print(x)
"); do
  grep -q "\"$f\"" val_ns.jsonl 2>/dev/null || timeout 900 nice -n 10 python3 val_ns.py certs/$f 200 3 7 > /dev/null 2>&1
done
echo done_val
