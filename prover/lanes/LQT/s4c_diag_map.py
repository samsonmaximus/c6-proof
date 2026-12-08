#!/usr/bin/env python3
"""s4c_diag_map.py (L-QT, round 2, task 4): where is the depth-2 hand design T(2,1) of TPROOF section 8 infeasible on the 4-leaf star with centre?
 Regions: leaves sorted (x1 <= x2 <= x3 <= x4, by renaming) and lo <= n/lam <= hi (n = total leaf mass).  No growth (one round).
   python3 s4c_diag_map.py TL lo,hi [lo,hi ...]       (percent)"""
import sys, os, json, time
import dq, grow, diag_cover, s4c_cover
HERE = os.path.dirname(os.path.abspath(__file__)); ROWS = '11111./11..../1.1.../1..1../1...1./.....1'; S = sorted(dq.parse_S(ROWS)); tl = float(sys.argv[1])
for sl in sys.argv[2:]:
    lo, hi = map(int, sl.split(',')); tag = 'S4c_T21_n%02d_%02d' % (lo, hi); t0 = time.time()
    res, rec = grow.grow(S, [((2, 2), 1)], s4c_cover.region(lo, hi), tl, tag=tag, l2={0: diag_cover.hand(2, 1)}, rounds=1, export=os.path.join(HERE, 'certs', tag + '.json'))
    h = rec['rounds'][-1]; out = dict(tag=tag, lo=lo, hi=hi, design='T(2,1), 14 nodes, no growth', result=h['result'], cuts=h['cuts'], D=h.get('D'), cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
    open(os.path.join(HERE, 's4c_diag_map.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
