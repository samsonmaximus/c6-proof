#!/usr/bin/env python3
"""s4c_centre.py (L-QT, round 2; design asked by the lead): the 4-leaf star with centre on lo <= n/lam <= hi (leaves sorted by renaming), with requirement
 nodes ON the centre rows:   level 1: for every colour c in COLS a word p_c that covers a (0,0)-row in colour c (they exist by the covering condition);
 below them conditional nodes grown from the LP solution (grow.py: for every (u,v,p_c)-type with mass and colour c3 outside the type, cov(p_c, type, c3)).
   python3 s4c_centre.py TL lo hi [cols=1,2,3,4,5] [maxnew=30] [rounds=6]"""
import sys, os, json, time
import dq, grow, s4c_cover
HERE = os.path.dirname(os.path.abspath(__file__)); S = sorted(dq.parse_S('11111./11..../1.1.../1..1../1...1./.....1'))
tl = float(sys.argv[1]); lo, hi = int(sys.argv[2]), int(sys.argv[3]); cols = [1, 2, 3, 4, 5]; maxnew = 30; rounds = 6
for a in sys.argv[4:]:
    if a.startswith('cols='): cols = [int(x) for x in a[5:].split(',')]
    if a.startswith('maxnew='): maxnew = int(a[7:])
    if a.startswith('rounds='): rounds = int(a[7:])
tag = 'S4c_centre_n%02d_%03d_c%s' % (lo, hi, ''.join(map(str, cols))); t0 = time.time()
res, rec = grow.grow(S, [((0, 0), c) for c in cols], s4c_cover.region(lo, hi), tl, tag=tag, mode='out', maxnew=maxnew, rounds=rounds, export=os.path.join(HERE, 'certs', tag + '.json'), verbose=True)
out = dict(tag=tag, lo=lo, hi=hi, cols=cols, maxnew=maxnew, result=res, rounds=[dict(nodes=x['nodes'], result=x['result'], cuts=x['cuts'], sec=x['sec'], new=x.get('new'), D=x.get('D')) for x in rec['rounds']],
           l2={str(k): [[list(s), c] for s, c in v] for k, v in rec.get('l2', {}).items()} if isinstance(rec.get('l2'), dict) and res != 'INFEASIBLE' else rec.get('l2'), cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
open(os.path.join(HERE, 's4c_centre.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'l2'}), flush=True)
