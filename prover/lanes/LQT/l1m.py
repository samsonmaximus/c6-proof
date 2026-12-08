#!/usr/bin/env python3
"""l1m.py (L-QT, round 4): PLAIN depth-1 instance L1 (every first word: one coverage node cov(root, cell, colour) per demand; no mixed row) on intervals of the m-axis of a block class.
   python3 l1m.py TL GRID cls [cls ...] [x]      (x: export certificates certs/c<cls>_L1_m<lo>_<hi>.json for INFEASIBLE intervals)
 Record per (class, interval) in l1m.jsonl: result, cuts, nodes, feasible table."""
import sys, os, json, time
from fractions import Fraction as Fr
import dq, grow_run, ns_m
HERE = os.path.dirname(os.path.abspath(__file__))
def run(c, rows, lo, hi, tl, export=False, extra_nodes=None):
    S = sorted(dq.parse_S(rows)); b = ns_m.block(S); hs = ns_m.hyps(b[0], b[1], lo, hi); I = dq.Inst(S, minagr=True, hyps=[grow_run.parse(S, h) for h in hs]); n1 = {}
    for s in S:
        for col in range(6):
            if col not in s: n1[(s, col)] = I.add_cov(0, s, col)
    for (s, col), sig, c3 in (extra_nodes or []): I.add_cov(n1[(s, col)], sig, c3)
    I.finalize(); t0 = time.time(); res, it = I.run(tlimit=tl); D = None; cert = None
    if res == 'FEASIBLE': D = {'%d%d' % I.S[t]: round(v, 4) for t, v in I.model['sol'][0].items()}
    if res == 'INFEASIBLE' and export and I.unverified == 0:
        cert = 'c%s_L1_m%s_%s.json' % (c, str(lo).replace('/', 'o'), str(hi).replace('/', 'o')); I.export(os.path.join(HERE, 'certs', cert), name=cert[:-5])
    return dict(cls=int(c), block=list(b), lo=str(lo), hi=str(hi), hyps=hs, result=res, cuts=len(I.cuts), nodes=len(I.nodes), D=D, m=(D['%d%d' % b] if D else None), cert=cert, sec=round(time.time() - t0, 1))
if __name__ == '__main__':
    tl = float(sys.argv[1]); G = [Fr(x) for x in sys.argv[2].split(',')]; T = {t['cls']: t for t in json.load(open(os.path.join(HERE, 'targets.json')))}; ex = 'x' in sys.argv
    for c in [a for a in sys.argv[3:] if a != 'x']:
        out = []
        for lo, hi in zip(G, G[1:]):
            r = run(c, T[int(c)]['rows'], lo, hi, tl, ex); open(os.path.join(HERE, 'l1m.jsonl'), 'a').write(json.dumps(r) + '\n'); out.append('%s-%s:%s%s' % (lo, hi, r['result'][:3], ('@%.2f' % r['m']) if r['m'] is not None else ''))
        print(c, ' '.join(out), flush=True)
