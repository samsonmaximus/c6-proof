# rreg2.py (L-QR round 2): register INFEASIBLE results of rscanreg.py (tree T(a,b) inside the region of the pair {d,c2}) as status records.
import json, os
import rlist, rsum, rstatus
SCR = rstatus.SCR; L = rlist.load('all'); have = set()
if os.path.exists(SCR + 'round2.jsonl'): have = {json.loads(l)['cert'] for l in open(SCR + 'round2.jsonl')}
for l in open(SCR + 'scanreg.jsonl'):
    r = json.loads(l)
    if r['result'] != 'INFEASIBLE' or not r.get('cert') or r['cert'] in have: continue
    i = r['idx']; e = L[i]; m = e['miss'][0] if len(e['miss']) == 1 else None; P = tuple(sorted(r['region']))
    orb = [o for PP, o in rsum.pair_orbits(e['S'], m, 'diag') if P in o][0]
    rec = dict(idx=i, scheme='diag' if r['xh'] == '-' else 'diag+split', region=list(r['region']), d=r['tree'][0], c2=r['tree'][1], result='INFEASIBLE', cert=r['cert'], orbit=orb, sec=r['sec'], cuts=r['cuts'], xh=r['xh'] if r['xh'] != '-' else '', round=2)
    open(SCR + 'round2.jsonl', 'a').write(json.dumps(rec) + '\n'); have.add(r['cert']); print('registered', r['cert'], 'region', P, 'orbit', orb)
