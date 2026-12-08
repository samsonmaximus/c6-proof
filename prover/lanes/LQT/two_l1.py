#!/usr/bin/env python3
"""two_l1.py (L-QT, round 2): the scheme of TPROOF section 8 with TWO level-1 words:  p1 covers a row of A_d in colour c2  AND  p2 covers a row
 of A_c2 in colour d (both exist by the covering condition), each with its 12 hand conditional nodes; hypotheses H(d,c2).  Optional growth.
   python3 two_l1.py NAME 'rowstring' d c2 TL [rounds=1] [maxnew=24]"""
import sys, os, json, time
import dq, grow, diag_cover
HERE = os.path.dirname(os.path.abspath(__file__))
name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); d, c2 = int(sys.argv[3]), int(sys.argv[4]); tl = float(sys.argv[5]); rounds = 1; maxnew = 24
for a in sys.argv[6:]:
    if a.startswith('rounds='): rounds = int(a[7:])
    if a.startswith('maxnew='): maxnew = int(a[7:])
tag = '%s_two_%d%d' % (name, d, c2); t0 = time.time()
res, rec = grow.grow(S, [((d, d), c2), ((c2, c2), d)], diag_cover.hyps(S, d, c2), tl, tag=tag, l2={0: diag_cover.hand(d, c2), 1: diag_cover.hand(c2, d)}, rounds=rounds, maxnew=maxnew, export=os.path.join(HERE, 'certs', tag + '.json'), verbose=True)
out = dict(name=name, S=sys.argv[2], d=d, c2=c2, scheme='two level-1 words', rounds_allowed=rounds, tl=tl, result=res, rounds=[(x['nodes'], x['result'], x['cuts'], x['sec']) for x in rec['rounds']],
           last_D=([x.get('D') for x in rec['rounds'] if x.get('D')] or [None])[-1], cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
open(os.path.join(HERE, 'two_l1.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'S'}), flush=True)
