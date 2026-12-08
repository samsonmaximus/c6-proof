#!/usr/bin/env python3
"""far_tri.py (L-QT): like near_tri.py for an arbitrary region given by linear hypotheses on D (design 'one', classes A_g).
   python3 far_tri.py NAME 'rowstring' TAG q tl  HYP...       HYP = 'c1*ab+c2*cd+...>=K'  meaning  c1*D(a,b) + c2*D(c,d) + ... >= K*lam/100   ('off' = all off-diagonal cells)
 Prints the minimal infeasible weight of every link on the region (0 = the one-word instance is infeasible there without any mixed row),
 the best triangles, and builds the bundle of the best one if its three weights are positive and sum to <= q."""
import sys, os, json, time, itertools
import dq, tri, mkbundle, near_tri
HERE = os.path.dirname(os.path.abspath(__file__))
def parse_h(S, spec):
    l, r = spec.split('>='); co = {}
    for term in l.split('+'):
        c, cell = term.split('*')
        if cell == 'off':
            for s in S:
                if s[0] != s[1]: co[s] = co.get(s, 0) + int(c) * 100
        else: co[(int(cell[0]), int(cell[1]))] = co.get((int(cell[0]), int(cell[1])), 0) + int(c) * 100
    return (co, int(r))
if __name__ == '__main__':
    name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); tag = sys.argv[3]; q = int(sys.argv[4]); tl = float(sys.argv[5]); hy = [parse_h(S, x) for x in sys.argv[6:]]
    diag = [g for g in range(6) if (g, g) in S]; K = {}; t0 = time.time()
    for g in diag:
        for c in range(6):
            if c == g: continue
            for h in diag:
                if h in (g, c): continue
                e, st, _ = tri.max_eps(S, hy, (g, g), c, [(h, h)], h, 'one', q, tl)
                K[(g, c, h)] = None if st in ('full', 'unknown') else (0 if st == 'dead' else int(round(e * q)) + 1)
                if st == 'dead': break                                   # the instance without mixed row is infeasible: all targets h are dead
            if K.get((g, c, h)) == 0:
                for h2 in diag:
                    if h2 not in (g, c): K[(g, c, h2)] = 0
    res = []
    for p in near_tri.tri_list(S):
        ks = [K[(p[0], p[1], p[4])], K[(p[2], p[3], p[0])], K[(p[4], p[5], p[2])]]           # links i = 1, 2, 3
        res.append((None if any(k is None for k in ks) else sum(max(k, 1) for k in ks), p, ks))
    res.sort(key=lambda t: (t[0] is None, t[0] or 0))
    dead = sorted({(g, c) for (g, c, h), k in K.items() if k == 0})
    rec = dict(name=name, tag=tag, hyps=sys.argv[6:], q=q, dead_sources=dead, killing=sum(1 for r in res if r[0] is not None and r[0] <= q), best=[dict(sum=r[0], colours=r[1], kill=r[2]) for r in res[:4]], sec=round(time.time() - t0))
    if res[0][0] is not None and res[0][0] <= q:
        tot, col, ks = res[0]; a = [max(k, 1) for k in ks]; i = 0
        while sum(a) < q: a[i % 3] += 1; i += 1
        cls = [[(col[0], col[0])], [(col[2], col[2])], [(col[4], col[4])]]
        okb, info = mkbundle.make('far_%s_%s' % (name, tag), S, hy, cls, col, a, q, 'one', 300, statement='support %s; region %s (coefficients on cells of D, right side in percent of lam; off = all off-diagonal cells); classes A_%d, A_%d, A_%d; colours %s; weights %s/%d; design one' % (sys.argv[2], sys.argv[6:], col[0], col[2], col[4], list(col), a, q))
        rec['bundle'] = dict(ok=okb, weights=a, colours=col, file=info.get('bundle'))
    print(json.dumps(rec), flush=True); open(os.path.join(HERE, 'far_tri.jsonl'), 'a').write(json.dumps(rec) + '\n')
