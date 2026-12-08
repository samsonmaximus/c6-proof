#!/usr/bin/env python3
"""s4c_centre_hand.py (L-QT): star with centre, lo <= n/lam <= hi, leaves sorted; ONE word p covering a (0,0)-row in colour c, with the 12 hand
 conditional nodes ((g,g,g), c3), g outside {0,c}, c3 outside {0,c,g}.  No growth.     python3 s4c_centre_hand.py TL lo hi c [c ...]"""
import sys, os, json, time
import dq, grow, diag_cover, s4c_cover
HERE = os.path.dirname(os.path.abspath(__file__)); S = sorted(dq.parse_S('11111./11..../1.1.../1..1../1...1./.....1')); tl = float(sys.argv[1]); lo, hi = int(sys.argv[2]), int(sys.argv[3])
for c in map(int, sys.argv[4:]):
    tag = 'S4c_centre_hand_n%02d_%03d_c%d' % (lo, hi, c); t0 = time.time()
    res, rec = grow.grow(S, [((0, 0), c)], s4c_cover.region(lo, hi), tl, tag=tag, l2={0: diag_cover.hand(0, c)}, rounds=1, export=os.path.join(HERE, 'certs', tag + '.json'))
    h = rec['rounds'][-1]; out = dict(tag=tag, lo=lo, hi=hi, design='p covers a (0,0)-row in colour %d; 12 hand conditional nodes' % c, result=h['result'], nodes=h['nodes'], cuts=h['cuts'], D=h.get('D'), cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
    open(os.path.join(HERE, 's4c_centre.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
