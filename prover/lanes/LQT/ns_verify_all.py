#!/usr/bin/env python3
"""ns_verify_all.py: for every closing pair recorded in nscheme2.jsonl (optionally name prefix filter), run ns_verify (both verifiers) and ns_stmt (form check).  Resumable."""
import json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); pairs = []
for l in open(os.path.join(HERE, 'nscheme2.jsonl')):
    r = json.loads(l)
    if r.get('summary') and r['closing'] and r['name'] != 's4c':
        for c1, c2 in r['closing']:
            if (c1, c2) not in pairs: pairs.append((c1, c2))
done = set()
if os.path.exists(os.path.join(HERE, 'ns_stmt.jsonl')): done = {(json.loads(l)['C1'], json.loads(l)['C2']) for l in open(os.path.join(HERE, 'ns_stmt.jsonl'))}
for c1, c2 in pairs:
    f1, f2 = [os.path.join(HERE, 'certs', x) for x in (c1, c2)]
    if not (os.path.exists(f1) and os.path.exists(f2)): print('MISSING', c1, c2, flush=True); continue
    subprocess.run(['python3', os.path.join(HERE, 'ns_verify.py'), f1, f2], capture_output=True)
    if (c1, c2) not in done: subprocess.run(['python3', os.path.join(HERE, 'ns_stmt.py'), f1, f2], capture_output=True)
print('pairs', len(pairs))
