#!/usr/bin/env python3
"""sfam_aw.py: average-word instances for the open classes.  python3 sfam_aw.py KIND TREE TL cls ...     KIND = AW | AWu ; TREE = none | all (conditional words on every (g,g,g), with MC)
 Region t >= 2 lam (1 + 1/50), plus the WLOG order.  Six cases (cell (g0,g0), colour c), g0 = the first diagonal colour.  Records sfam.jsonl (every FEASIBLE table); certificates certs_sf/."""
import sys, os, json, itertools, dq, sfam
HERE = sfam.HERE; os.makedirs(os.path.join(HERE, 'certs_sf'), exist_ok=True)
def order(S):
    S = set(S); out = []
    for i, j in itertools.combinations(range(6), 2):
        pi = list(range(6)); pi[i], pi[j] = j, i
        if {(pi[a], pi[b]) for a, b in S} == S: out.append(({(i, i): 1, (j, j): -1}, 0))
    return out
if __name__ == '__main__':
    kind, tree, tl = sys.argv[1], sys.argv[2], float(sys.argv[3]); T = {t['cls']: t for t in json.load(open(os.path.join(HERE, 'targets.json')))}
    for c_ in sys.argv[4:]:
        cls = int(c_); S = sorted(dq.parse_S(T[cls]['rows'])); hy = order(S) + [sfam.t_hyp(S, True)]; cell = (0, 0); res = []
        for c in range(6):
            tag = 'c%d_thi_%s_s%d%dc%d_%s' % (cls, kind, cell[0], cell[1], c, tree)
            r = sfam.inst_aw(S, hy, cell, c, kind, (range(6) if tree == 'all' else ()), True, tl, os.path.join(HERE, 'certs_sf', tag + '.json'))
            r.update(cls=cls, rows=T[cls]['rows'], stage='aw', kind=kind, tree=tree, cell=list(cell), c=c, region='t>=2.04lam+order'); open(os.path.join(HERE, 'sfam.jsonl'), 'a').write(json.dumps(r) + '\n'); res.append(r)
        fe = [r for r in res if r['result'] == 'FEASIBLE']
        print(cls, kind, tree, ''.join(r['result'][0] for r in res), '| feasible:', ['c=%d t=%.2f zero=%s' % (r['c'], sum(v for k, v in r['D'].items() if k[0] == k[1]), ','.join(k for k, v in sorted(r['D'].items()) if v < 0.005)) for r in fe][:6], flush=True)
