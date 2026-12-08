#!/usr/bin/env python3
"""near_tri.py (L-QT): triangle certificates for the NEAR region of a full-diagonal support S:
       R(theta) = { D with support S :  delta(D) := sum of the off-diagonal cells of D  <=  theta * lam }      (theta = P/100).
 Design 'one' (the node (u,v,w) alone), classes T_i = the agreement class A_{g_i} = cell (g_i,g_i).  No renaming is used: R(theta) is
 invariant under every colour permutation and under exchanging u and v, and each certificate covers all of R(theta).
 For a link (g, c; h) the minimal infeasible weight on R(theta) is found by bisection (D free in the region).  The best triangle is then
 certified (mkbundle) for the largest theta of the list for which the three weights sum to <= q.
   python3 near_tri.py NAME 'rowstring' [q] [tl] [theta list in percent ...]
"""
import sys, os, json, time, itertools
import dq, tri, mkbundle
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'near_tri.jsonl')

def region(S, P):
    off = [s for s in S if s[0] != s[1]]
    return [({s: -100 for s in off}, -P)] if P < 600 else []          # delta < 6*lam always: P >= 600 means ALL D with support S

def link(S, P, g, c, h, q, tl, cache):
    key = (P, g, c, h)
    if key not in cache:
        e, st, _ = tri.max_eps(S, region(S, P), (g, g), c, [(h, h)], h, 'one', q, tl)
        cache[key] = None if st in ('full', 'unknown') else (0 if st == 'dead' else int(round(e * q)) + 1)
    return cache[key]

def tri_list(S):
    diag = [g for g in range(6) if (g, g) in S]; out = []
    for p in itertools.permutations(range(6)):
        if p[0] < p[2] and p[0] < p[4] and all(p[i] in diag for i in (0, 2, 4)): out.append(p)
    return out

def best(S, P, q, tl, cache, cands):
    res = []
    for p in cands:
        ks = [link(S, P, p[0], p[1], p[4], q, tl, cache), link(S, P, p[4], p[5], p[2], q, tl, cache), link(S, P, p[2], p[3], p[0], q, tl, cache)]   # links 1->3, 3->2, 2->1
        res.append((None if any(k is None for k in ks) else sum(ks), p, ks))
    res.sort(key=lambda t: (t[0] is None, t[0] if t[0] is not None else 0)); return res

if __name__ == '__main__':
    name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); q = int(sys.argv[3]) if len(sys.argv) > 3 else 60; tl = float(sys.argv[4]) if len(sys.argv) > 4 else 30
    thetas = [int(x) for x in sys.argv[5:]] or [5, 10, 15, 20, 25, 30, 40, 50]
    cache = {}; cands = tri_list(S); last = None; t0 = time.time()
    for P in thetas:
        res = best(S, P, q, tl, cache, cands); ok = [r for r in res if r[0] is not None and r[0] <= q]
        rec = dict(name=name, S=sys.argv[2], theta=P, q=q, triangles=len(res), killing=len(ok), best=[dict(sum=r[0], colours=r[1], kill=r[2]) for r in res[:3]], sec=round(time.time() - t0))
        open(LOG, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
        if not ok: break
        last = (P, ok[0]); cands = [r[1] for r in res[:12]]                # larger theta: only the best triangles are followed
    if last:
        P, (tot, col, ks) = last; a = [ks[0], ks[2], ks[1]]; i = 0      # ks is in the order of the links 1->3, 3->2, 2->1 = (i=1, i=3, i=2)
        while sum(a) < q: a[i % 3] += 1; i += 1
        bname = 'near_%s_d%02d' % (name, P); cls = [[(col[0], col[0])], [(col[2], col[2])], [(col[4], col[4])]]
        st = 'support %s; region: off-diagonal mass of D <= %d%% of lam (600%% = no restriction: every D with this support); classes A_%d, A_%d, A_%d; colours %s; weights %s/%d; design: the node (u,v,w) alone' % (sys.argv[2], P, col[0], col[2], col[4], list(col), a, q)
        okb, info = mkbundle.make(bname, S, region(S, P), cls, col, a, q, 'one', 300, statement=st)
        rec = dict(name=name, what='bundle', theta=P, colours=col, weights=a, q=q, ok=okb, bundle=info.get('bundle'), recs=[(r['name'], r['result'], r['cuts']) for r in info['records']])
        open(LOG, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
    else: print(json.dumps(dict(name=name, what='no triangle kills the first region', theta=thetas[0])), flush=True)
