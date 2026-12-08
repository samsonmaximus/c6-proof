#!/usr/bin/env python3
"""grow_run.py (L-QT, round 2): one growth run (grow.py) for an arbitrary full-diagonal support with explicit hypotheses.
   python3 grow_run.py TAG 'rowstring' d c2 TL [maxnew=N] [mode=out] HYP ...       HYP = 'xy>=zw' meaning D(x,y) >= D(z,w)   (sums: 'xy+pq>=zw')
 Level 1: p covers an A_d-row in colour c2; round 0 = the 12 conditional nodes of T(d,c2) (diag_cover.hand)."""
import sys, os, json, time
import dq, grow, diag_cover
HERE = os.path.dirname(os.path.abspath(__file__))
def parse(S, spec):
    l, r = spec.split('>='); co = {}
    for side, sg in ((l, 1), (r, -1)):
        for t in side.split('+'):
            if t in ('0', ''): continue
            s = (int(t[0]), int(t[1])); assert s in S, s; co[s] = co.get(s, 0) + sg
    return ({k: v for k, v in co.items() if v}, 0)
if __name__ == '__main__':
    tag = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); d, c2 = int(sys.argv[3]), int(sys.argv[4]); tl = float(sys.argv[5]); maxnew = 200; mode = 'out'; hy = []
    for a in sys.argv[6:]:
        if a.startswith('maxnew='): maxnew = int(a[7:])
        elif a.startswith('mode='): mode = a[5:]
        else: hy.append(parse(S, a))
    t0 = time.time(); res, rec = grow.grow(S, [((d, d), c2)], hy, tl, tag=tag, l2={0: diag_cover.hand(d, c2)}, mode=mode, maxnew=maxnew, rounds=12, export=os.path.join(HERE, 'certs', tag + '.json'), verbose=True)
    out = dict(tag=tag, S=sys.argv[2], d=d, c2=c2, hyps=[a for a in sys.argv[6:] if '>=' in a], maxnew=maxnew, mode=mode, result=res, rounds=[(x['nodes'], x['result'], x['cuts'], x['sec']) for x in rec['rounds']],
               last_D=([x.get('D') for x in rec['rounds'] if x.get('D')] or [None])[-1], cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
    open(os.path.join(HERE, 'grow_run.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'S'}), flush=True)
