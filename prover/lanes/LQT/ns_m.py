#!/usr/bin/env python3
"""ns_m.py (L-QT, round 4): cover of the m-axis for a support with a BLOCK {i,j} (cells (i,i),(i,j),(j,i),(j,j) and no other cell in the rows and columns i, j).
 Line sums give D(i,j) = D(j,i) = m and D(i,i) = D(j,j) = lam - m, so  m >= (p/q) lam  <=>  (q-p) D(i,j) - p D(i,i) >= 0   and   m <= (p/q) lam  <=>  p D(i,i) - (q-p) D(i,j) >= 0.
 For each interval [g_k, g_{k+1}] of the grid the row-dichotomy scan (nscheme2.py) is run with these two hypotheses (plus the WLOG order for the transpositions that fix them).
   python3 ns_m.py TL BUDGET MODE GRID cls [cls ...]        GRID = e.g. 0,1/5,2/5,3/5,4/5,1  (intervals)  or  pt:1/10,3/10  (single values of m/lam)      MODE = diag | full
 Records: nscheme2.jsonl (regions named free_m<lo>_<hi>s) and one line per class in ns_m.jsonl."""
import sys, os, json, subprocess, time
from fractions import Fraction as Fr
import dq
HERE = os.path.dirname(os.path.abspath(__file__))
def block(S):
    S = set(S)
    for i in range(6):
        for j in range(i + 1, 6):
            if {(i, i), (i, j), (j, i), (j, j)} <= S and all(s in ((i, i), (i, j), (j, i), (j, j)) for s in S if i in s or j in s): return i, j
    return None
def hyps(i, j, lo, hi):
    out = []; rep = lambda cell, k: '+'.join(['%d%d' % cell] * k)
    if lo > 0: out.append(rep((i, j), lo.denominator - lo.numerator) + '>=' + rep((i, i), lo.numerator))
    if hi < 1: out.append(rep((i, i), hi.numerator) + '>=' + rep((i, j), hi.denominator - hi.numerator))
    return out
if __name__ == '__main__':
    tl, budget, mode, grid = sys.argv[1:5]; pt = grid.startswith('pt:'); G = [Fr(x) for x in grid[3 if pt else 0:].split(',')]; T = {t['cls']: t for t in json.load(open(os.path.join(HERE, 'targets.json')))}
    for c in sys.argv[5:]:
        t = T[int(c)]; S = dq.parse_S(t['rows']); b = block(S); res = []
        if b is None: print(c, 'no block', flush=True); continue
        for lo, hi in (zip(G, G) if pt else zip(G, G[1:])):
            tag = 'm%s_%s' % (str(lo).replace('/', 'o'), str(hi).replace('/', 'o')); t0 = time.time()
            cmd = ['nice', '-n', '10', 'python3', os.path.join(HERE, 'nscheme2.py'), 'c%s' % c, t['rows'], tl, 'mode=' + mode, 'sym', 'trees=none,ac', 'first', 'budget=' + budget, 'rtag=' + tag] + ['hyp=' + h for h in hyps(b[0], b[1], lo, hi)]
            p = subprocess.run(cmd, capture_output=True, text=True, cwd=HERE); line = [l for l in p.stdout.splitlines() if 'CLOSING' in l or 'already' in l]
            closed = bool(line) and ('CLOSING: [(' in line[-1] or 'closed = True' in line[-1]); res.append([str(lo), str(hi), closed, round(time.time() - t0, 1), (line[-1][-70:] if line else p.stderr[-200:])])
        out = dict(cls=int(c), block=list(b), mode=mode, grid=grid, intervals=res, all_closed=all(r[2] for r in res))
        open(os.path.join(HERE, 'ns_m.jsonl'), 'a').write(json.dumps(out) + '\n'); print(c, b, mode, [(r[0], r[1], 'CLOSED' if r[2] else 'open', r[3]) for r in res], flush=True)
