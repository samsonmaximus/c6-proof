#!/usr/bin/env python3
"""power2.py (L-QT): power table of the triangle rule at a FIXED D for ARBITRARY cells as classes (Evidence).
 e(s, c; t, g) := largest eps (grid 1/q) for which the one-word instance
     "w covers a row of class s in colour c and mu_w(rows of class t with w != g) >= eps*D(t)"   is FEASIBLE (design 'one').
 Classes considered for the target colour g:  the cells t of S with g in t (diagonal (g,g), (g,x), (x,g));  mode 'diag': t = (g,g) only.
 Triangle = (cells s1,s2,s3; colours g1,c1,g2,c2,g3,c3) with g_i in s_i:   value = e(s1,c1;s3,g3) + e(s3,c3;s2,g2) + e(s2,c2;s1,g1).
 "kill" = the three smallest infeasible grid weights (e + 1/q each) sum to <= 1.
   python3 power2.py NAME 'rowstring' 'cell=val,...' TOT [diag|all] [q] [tl]
"""
import sys, json, itertools, os, time
import dq, tri
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'power2.jsonl')

def table(name, S, D, tot, mode='diag', q=32, tl=30):
    S = sorted(S); hyps = tri.fixD(S, D, tot); Dk = {'%d%d' % s: D[s] for s in S}; done = {}
    if os.path.exists(OUT):
        for l in open(OUT):
            r = json.loads(l)
            if r['name'] == name and r['D'] == Dk and r['tot'] == tot and r['q'] == q: done[(tuple(r['s']), r['c'], tuple(r['t']), r['g'])] = r
    cls = {g: [t for t in S if (t == (g, g) if mode == 'diag' else g in t)] for g in range(6)}
    srcs = sorted({t for g in range(6) for t in cls[g]}); E = {}
    for s in srcs:
        for c in range(6):
            for g in range(6):
                if g == c: continue
                for t in cls[g]:
                    key = (s, c, t, g)
                    if key not in done:
                        t0 = time.time(); e, st, cache = tri.max_eps(S, hyps, s, c, [t], g, 'one', q, tl)
                        r = dict(name=name, D=Dk, tot=tot, q=q, s=list(s), c=c, t=list(t), g=g, emax=e, status=st, sec=round(time.time() - t0, 2))
                        open(OUT, 'a').write(json.dumps(r) + '\n'); done[key] = r
                    E[key] = done[key]
    return E, cls

def val(r, q):
    """(emax for the sum, kill weight or None)"""
    if r['status'] == 'dead': return 0.0, 0.0
    if r['status'] in ('full', 'unknown'): return 1.0, None
    return r['emax'], r['emax'] + 1.0 / q

def triangles(E, cls, q):
    out = []
    for (g1, c1, g2, c2, g3, c3) in itertools.permutations(range(6)):
        if not (g1 < g2 and g1 < g3): continue
        for s1 in cls[g1]:
            for s2 in cls[g2]:
                for s3 in cls[g3]:
                    ks = [(s1, c1, s3, g3), (s3, c3, s2, g2), (s2, c2, s1, g1)]
                    if any(k not in E for k in ks): continue
                    v = [val(E[k], q) for k in ks]
                    out.append((sum(x[0] for x in v), None if any(x[1] is None for x in v) else sum(x[1] for x in v), (g1, c1, g2, c2, g3, c3), (s1, s2, s3), [x[0] for x in v]))
    out.sort(key=lambda t: t[0]); return out

def summary(name, Dstr, tr, q, extra=None):
    import collections
    hist = collections.Counter(min(int(t[0] * 4), 12) / 4 for t in tr)
    d = dict(name=name, D=Dstr, q=q, triangles=len(tr), kills=sum(1 for t in tr if t[1] is not None and t[1] <= 1 + 1e-9), min_sum=round(tr[0][0], 4), median_sum=round(tr[len(tr) // 2][0], 4), max_sum=round(tr[-1][0], 4),
             best=[dict(sum=round(t[0], 4), kill_weights_sum=(None if t[1] is None else round(t[1], 4)), colours=t[2], classes=[list(s) for s in t[3]], e=[round(x, 4) for x in t[4]]) for t in tr[:3]],
             histogram_of_sums_by_quarter={str(k): v for k, v in sorted(hist.items())})
    if extra: d.update(extra)
    return d

if __name__ == '__main__':
    name = sys.argv[1]; S = dq.parse_S(sys.argv[2]); D = {}
    for it in sys.argv[3].split(','):
        k, v = it.split('='); D[(int(k[0]), int(k[1]))] = int(v)
    tot = int(sys.argv[4]); mode = sys.argv[5] if len(sys.argv) > 5 else 'diag'; q = int(sys.argv[6]) if len(sys.argv) > 6 else 32; tl = float(sys.argv[7]) if len(sys.argv) > 7 else 30
    t0 = time.time(); E, cls = table(name, S, D, tot, mode, q, tl); tr = triangles(E, cls, q)
    d = summary(name, sys.argv[3], tr, q, dict(mode=mode, tot=tot, entries=len(E), unknown=sum(1 for r in E.values() if r['status'] == 'unknown'), sec=round(time.time() - t0)))
    print(json.dumps(d), flush=True); open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'power2_summary.jsonl'), 'a').write(json.dumps(d) + '\n')
