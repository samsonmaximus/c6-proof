#!/usr/bin/env python3
"""ns_batch.py: nscheme2 over targets.json, one engine process at a time.  python3 ns_batch.py TL BUDGET trees stage(free|regions) [cls ...]
 Stage 'free': one hypothesis-free instance set with the WLOG symmetric order.  Stage 'regions': the cover by the two largest active diagonal cells, with the order.
 A class closed at stage 'free' (record in nscheme2.jsonl) is skipped at stage 'regions'."""
import sys, json, subprocess, os, time
HERE = os.path.dirname(os.path.abspath(__file__)); tl, budget, trees, stage = sys.argv[1:5]; only = [int(x) for x in sys.argv[5:]]
T = json.load(open(os.path.join(HERE, 'targets.json')))
def closed_free():
    out = set()
    if os.path.exists(os.path.join(HERE, 'nscheme2.jsonl')):
        for l in open(os.path.join(HERE, 'nscheme2.jsonl')):
            r = json.loads(l)
            if r.get('summary') and r['region'] in ('free', 'frees') and r['closing']: out.add(r['name'])
    return out
for t in T:
    if only and t['cls'] not in only: continue
    name = 'c%d' % t['cls']
    if stage == 'regions' and name in closed_free(): continue
    cmd = ['nice', '-n', '10', 'python3', os.path.join(HERE, 'nscheme2.py'), name, t['rows'], tl, 'mode=' + ('full' if stage == 'full' else 'diag'), 'sym', 'trees=' + trees, 'first', 'budget=' + budget] + (['regions'] if stage == 'regions' else [])
    t0 = time.time(); p = subprocess.run(cmd, capture_output=True, text=True, cwd=HERE)
    lines = [l for l in p.stdout.splitlines() if 'CLOSING' in l or 'already' in l]
    open(os.path.join(HERE, 'ns_batch.log'), 'a').write('\n'.join(lines) + ('\nERR ' + p.stderr[-400:] if p.returncode else '') + '\n')
    print(name, t['shape'], stage, round(time.time() - t0, 1), '|', ' || '.join(l[:150] for l in lines), flush=True)
