#!/usr/bin/env python3
"""small_cover.py (L-QT, round 2): the scheme of TPROOF section 8 with the 4-NODE design, for a full-diagonal support with exactly two pinned colours a, b.
 For every orbit of unordered pairs {d,c2} of active colours (under Stab(S)) and both orientations:  hypotheses H(d,c2);  instance
   node 1: p covers a row of A_d in colour c2;   node 2: IF a row with u = v = p = a exists, a word covers one such row in colour b;   node 3: same with a, b exchanged.
 No growth.  Resumable (small_cover.jsonl).     python3 small_cover.py NAME 'rowstring' TL"""
import sys, os, json, time
import dq, grow, diag_cover
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'small_cover.jsonl')
name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); tl = float(sys.argv[3])
pin = [g for g in range(6) if g not in diag_cover.active(S)]; assert len(pin) == 2 and all((g, g) in S for g in range(6)), pin; a, b = pin; l2 = [((a, a, a), b), ((b, b, b), a)]
done = set()
if os.path.exists(LOG):
    for l in open(LOG):
        r = json.loads(l)
        if r['name'] == name and r['result'] == 'INFEASIBLE': done.add(tuple(r['orbit_rep']))
for P, orb in diag_cover.orbits(S):
    if P in done: continue
    for d, c2 in ((P[1], P[0]), (P[0], P[1])):
        tag = '%s_small_%d%d_diag' % (name, d, c2); t0 = time.time()
        res, rec = grow.grow(S, [((d, d), c2)], diag_cover.hyps(S, d, c2), tl, tag=tag, l2={0: l2}, rounds=1, export=os.path.join(HERE, 'certs', tag + '.json'))
        h = rec['rounds'][-1]; out = dict(name=name, S=sys.argv[2], orbit_rep=list(P), orbit=[list(x) for x in orb], d=d, c2=c2, level2=[[list(s), c] for s, c in l2], result=h['result'], nodes=h['nodes'], cuts=h['cuts'], D=h.get('D'),
                                          cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
        open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('S',)}), flush=True)
        if h['result'] == 'INFEASIBLE': break
