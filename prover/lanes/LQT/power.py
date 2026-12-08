#!/usr/bin/env python3
"""power.py (L-QT): the power table of the triangle rule at a FIXED D (Evidence, not a certificate).
 e(s, c; h) := the largest eps (grid 1/q) such that the one-word instance
       "w covers a row of (u,v)-type s in colour c  and  mu_w(rows of class A_h = (h,h) with w != h) >= eps * D(h,h)"
 is FEASIBLE for the engine at this D (design 'one' = the node (u,v,w) alone; 'sub' = with the conditional words under w).
 A triangle (g1,c1,g2,c2,g3,c3) with T_i = A_{g_i} excludes D iff  e(g1,c1;g3) + e(g3,c3;g2) + e(g2,c2;g1) < 1  (then weights a_i/q just
 above the three values with sum <= 1 make all three instances infeasible); values are reported as (a_max + 1)/q = the smallest
 infeasible grid weight, so "sum <= 1" is exactly "a valid weight vector kills at this D".
   python3 power.py NAME 'rowstring' 'cell=val,cell=val,...' TOT [design] [q]
"""
import sys, json, itertools, os, time
import dq, tri
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'power.jsonl')

def table(name, S, D, tot, design='one', q=64, tl=60, srcs=None, log=True):
    S = sorted(S); hyps = tri.fixD(S, D, tot); done = {}
    if os.path.exists(OUT):
        for l in open(OUT):
            r = json.loads(l)
            if r['name'] == name and r['D'] == {'%d%d' % s: D[s] for s in S} and r['tot'] == tot and r['design'] == design and r['q'] == q: done[(tuple(r['cell']), r['c'], r['h'])] = r
    diag = [g for g in range(6) if (g, g) in S]; E = {}
    srcs = srcs or [(g, g) for g in diag]
    for cell in srcs:
        for c in range(6):
            for h in diag:
                if h == c or (h, h) == tuple(cell): continue
                key = (tuple(cell), c, h)
                if key not in done:
                    t0 = time.time(); e, st, cache = tri.max_eps(S, hyps, cell, c, [(h, h)], h, design, q, tl)
                    r = dict(name=name, D={'%d%d' % s: D[s] for s in S}, tot=tot, design=design, q=q, cell=list(cell), c=c, h=h, emax=e, status=st, sec=round(time.time() - t0, 1))
                    open(OUT, 'a').write(json.dumps(r) + '\n'); done[key] = r
                E[key] = done[key]
    return E

def kill_weight(r, q):
    """smallest grid weight a/q that makes the instance infeasible (None if none <= 1)."""
    if r['status'] == 'dead': return 0.0
    if r['status'] in ('full', 'unknown'): return None
    return r['emax'] + 1.0 / q

def triangles(E, q, diag_only=True):
    """all colour arrangements with T_i = A_{g_i}: returns sorted list (sum of kill weights, arrangement, weights)."""
    out = []
    for (g1, c1, g2, c2, g3, c3) in itertools.permutations(range(6)):
        if not (g1 < g2 and g1 < g3): continue           # cyclic rotation of (1,3,2) gives the same triangle
        ks = [((g1, g1), c1, g3), ((g3, g3), c3, g2), ((g2, g2), c2, g1)]
        if any(k not in E for k in ks): continue
        w = [kill_weight(E[k], q) for k in ks]
        emax = [E[k]['emax'] if E[k]['status'] != 'dead' else 0.0 for k in ks]
        out.append((sum(emax), None if any(x is None for x in w) else sum(w), (g1, c1, g2, c2, g3, c3), w))
    out.sort(key=lambda t: t[0]); return out

if __name__ == '__main__':
    name = sys.argv[1]; S = dq.parse_S(sys.argv[2]); D = {}
    for it in sys.argv[3].split(','):
        k, v = it.split('='); D[(int(k[0]), int(k[1]))] = int(v)
    tot = int(sys.argv[4]); design = sys.argv[5] if len(sys.argv) > 5 else 'one'; q = int(sys.argv[6]) if len(sys.argv) > 6 else 64
    t0 = time.time(); E = table(name, S, D, tot, design, q); tr = triangles(E, q)
    print(json.dumps(dict(name=name, D=sys.argv[3], design=design, sec=round(time.time() - t0), best=[(round(a, 4), b if b is None else round(b, 4), c, d) for a, b, c, d in tr[:5]], worst=round(tr[-1][0], 3), n_kill=sum(1 for t in tr if t[1] is not None and t[1] <= 1))))
