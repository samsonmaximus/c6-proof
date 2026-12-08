#!/usr/bin/env python3
"""s8_small.py (L-QT, round 2): which conditional nodes of T(d,c2) are needed?  Support 8, regions X and Y, level 1 as in the certificates,
 level 2 restricted to the two "pinned" nodes ((4,4,4), colour 5) and ((5,5,5), colour 4).  One round, no growth.  Evidence unless exported and verified.
   python3 s8_small.py TL"""
import sys, os, json, time
import dq, grow, s8
HERE = os.path.dirname(os.path.abspath(__file__)); tl = float(sys.argv[1])
REG = {'X': ([({(3, 3): 1, (1, 1): -1}, 0), ({(2, 2): 1, (0, 0): -1}, 0)], (3, 2)), 'Y': ([({(1, 1): 1, (3, 3): -1}, 0)], (2, 1))}
for nm, (hy, (d, c2)) in REG.items():
    for l2 in ([((4, 4, 4), 5), ((5, 5, 5), 4)], [((4, 4, 4), 5)]):
        tag = 's8_%s_small%d' % (nm, len(l2)); t0 = time.time()
        res, rec = grow.grow(s8.S8, [((d, d), c2)], hy, tl, tag=tag, l2={0: l2}, rounds=1, export=os.path.join(HERE, 'certs', tag + '.json'))
        h = rec['rounds'][-1]; out = dict(tag=tag, region=nm, level1=[d, d, c2], level2=[[list(s), c] for s, c in l2], result=h['result'], nodes=h['nodes'], cuts=h['cuts'], D=h.get('D'), cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
        open(os.path.join(HERE, 's8_small.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
