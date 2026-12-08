#!/usr/bin/env python3
"""small.py (L-QT, round 2): the 4-node design "level 1 + the two pinned nodes".  For a full-diagonal support with exactly two pinned colours a, b:
   node 1: p covers a row of A_d in colour c2 (unconditional);  node 2: IF a row with u = v = p = a exists, a word covers one such row in colour b;
   node 3: the same with a and b exchanged.     Hypotheses: H(d,c2) of TPROOF section 8 (HYP = diag) or none (HYP = none).  One round, no growth.
   python3 small.py NAME 'rowstring' d c2 HYP TL"""
import sys, os, json, time
import dq, grow, diag_cover
HERE = os.path.dirname(os.path.abspath(__file__))
name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); d, c2 = int(sys.argv[3]), int(sys.argv[4]); hyp = sys.argv[5]; tl = float(sys.argv[6])
pin = [g for g in range(6) if g not in diag_cover.active(S)]; assert len(pin) == 2 and all((g, g) in S for g in pin), pin; a, b = pin
hy = diag_cover.hyps(S, d, c2) if hyp == 'diag' else []; l2 = [((a, a, a), b), ((b, b, b), a)]
tag = '%s_small_%d%d_%s' % (name, d, c2, hyp); t0 = time.time()
res, rec = grow.grow(S, [((d, d), c2)], hy, tl, tag=tag, l2={0: l2}, rounds=1, export=os.path.join(HERE, 'certs', tag + '.json'))
h = rec['rounds'][-1]; out = dict(tag=tag, name=name, S=sys.argv[2], level1=[d, d, c2], level2=[[list(s), c] for s, c in l2], hyps=hyp, result=h['result'], nodes=h['nodes'], cuts=h['cuts'], D=h.get('D'), cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
open(os.path.join(HERE, 'small.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'S'}), flush=True)
