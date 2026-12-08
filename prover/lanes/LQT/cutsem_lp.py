#!/usr/bin/env python3
"""cutsem_lp.py (L-QT): semantic LP test of the cut clauses of a certificate, INCLUDING cuts that use mixed rows.
Independent of the multipliers: for every cut (and every automorphism image if `sym`) the clause computed by tqverify is
tested against the facts it is supposed to follow from.  LP over real measures (lambda = 1):
   variables  D(s) (s in S), mu_n(tau) for the nodes n of anc(X+);
   F1 marginals to every parent, F2 balance (line sums of D; the new word of every node), eps <= D(s), eps <= mu_n(req_n),
   the hypotheses on D with eta > 0, the agreement inequalities of the pairs with omega > 0, the MIXED ROWS with theta > 0,
   mu_n(tau) = 0 for every positive literal A_n(tau) of the clause;      maximise eps.
The clause is semantically valid iff the maximum is 0 (or the LP is infeasible).
Controls:  (A) for cuts with theta > 0 the same LP WITHOUT the mixed rows (the clause should then often be invalid: the cut
           really needs the row);   (B) the LP with one positive literal of the clause released.
   python3 cutsem_lp.py cert.json [max_cuts] [seed]"""
import sys, json, random, itertools
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import tqverify

def test(v, c, use_mrows=True, release=None):
    N = v.nodes; pos, guards, used, hg = v.cut(c); v.cl.pop()
    theta = {int(r): int(x) for r, x in c.get('theta', []) if int(x) > 0}; eta = {int(h): int(x) for h, x in c['eta'] if int(x) > 0}
    nodes = set()
    for n in used: nodes |= v.anc[n]
    for (n, tau) in pos: nodes |= v.anc[n]
    nodes = sorted(nodes - {0}); var = {}
    for s in v.S: var[(0, s)] = len(var)
    for n in nodes:
        for tau in v.types(n): var[(n, tau)] = len(var)
    EPS = len(var); nv = EPS + 1; R, Cc, Vv, lo, hi = [], [], [], [], []; nr = 0
    def row(items, l, h):
        nonlocal nr
        for col, val in items: R.append(nr); Cc.append(col); Vv.append(val)
        lo.append(l); hi.append(h); nr += 1
    for a in range(6):
        row([(var[(0, s)], 1) for s in v.S if s[0] == a], 1, 1); row([(var[(0, s)], 1) for s in v.S if s[1] == a], 1, 1)
    for s in v.S: row([(var[(0, s)], 1), (EPS, -1)], 0, np.inf)
    for n in nodes:
        nd = N[n]; w = nd['words']
        for P in nd['parents']:
            pw = N[P]['words']; px = [w.index(x) for x in pw]; grp = {}
            for tau in v.types(n): grp.setdefault(tuple(tau[i] for i in px), []).append(var[(n, tau)])
            for sig, cols in grp.items(): row([(cc, 1) for cc in cols] + [(var[(P, sig)], -1)], 0, 0)
        for x in nd['new']:
            i = w.index(x)
            for col in range(6): row([(var[(n, tau)], 1) for tau in v.types(n) if tau[i] == col], 1, 1)
        if nd['req']: row([(var[(n, tuple(nd['req']))], 1), (EPS, -1)], 0, np.inf)
    for h in eta:
        co, ka = v.hyps[h]; row([(var[(0, s)], x) for s, x in co.items()], ka, np.inf)
    for p in guards:
        n = v.home[p]; w = N[n]['words']; i, j = w.index(p[0]), w.index(p[1])
        if n not in nodes: continue
        row([(var[(n, tau)], int(tau[i] == tau[j]) - int(tau[0] == tau[1])) for tau in v.types(n) if (tau[i] == tau[j]) != (tau[0] == tau[1])], 0, np.inf)
    if use_mrows:
        for r in theta:
            n, tco, dco = v.mrows[r]; row([(var[(n, tau)], x) for tau, x in tco.items()] + [(var[(0, s)], -x) for s, x in dco.items()], 0, np.inf)
    ub = np.full(nv, np.inf); ub[EPS] = 1.0
    for k, (n, tau) in enumerate(pos):
        if release is not None and k == release: continue
        ub[var[(n, tau)]] = 0.0
    A = sp.csr_matrix((Vv, (R, Cc)), shape=(nr, nv)); lo = np.array(lo, dtype=float); hi = np.array(hi, dtype=float)
    eq = lo == hi; cost = np.zeros(nv); cost[EPS] = -1
    Aub = sp.vstack([-A[~eq]]) if (~eq).any() else None
    res = linprog(cost, A_ub=Aub, b_ub=(-lo[~eq] if Aub is not None else None), A_eq=A[eq], b_eq=lo[eq], bounds=list(zip(np.zeros(nv), ub)), method='highs')
    if res.status == 2: return 0.0, len(pos), bool(theta)
    assert res.status == 0, res.message
    return float(res.x[EPS]), len(pos), bool(theta)

if __name__ == '__main__':
    J = json.load(open(sys.argv[1])); mx = int(sys.argv[2]) if len(sys.argv) > 2 else 400; rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    v = tqverify.V(J); cuts = []
    for c in J['cuts']:
        cuts.append(c)
        if c.get('sym'): cuts += [v.image_cut(h, c) for h in J.get('auts', [])]
    if len(cuts) > mx: cuts = [c for c in cuts if any(int(x) > 0 for _, x in c.get('theta', []))][:mx // 2] + rnd.sample(cuts, mx // 2)
    st = dict(cert=sys.argv[1], cuts_tested=0, max_eps=0.0, invalid=0, with_mrow=0, ctrlA_tested=0, ctrlA_invalid_without_the_row=0, ctrlB_tested=0, ctrlB_invalid_with_a_literal_released=0)
    for c in cuts:
        e, npos, hasm = test(v, c); st['cuts_tested'] += 1; st['max_eps'] = max(st['max_eps'], e); st['invalid'] += e > 1e-7; st['with_mrow'] += hasm
        if hasm:
            e2, _, _ = test(v, c, use_mrows=False); st['ctrlA_tested'] += 1; st['ctrlA_invalid_without_the_row'] += e2 > 1e-7
        if npos and st['ctrlB_tested'] < 200:
            e3, _, _ = test(v, c, release=rnd.randrange(npos)); st['ctrlB_tested'] += 1; st['ctrlB_invalid_with_a_literal_released'] += e3 > 1e-7
    print(json.dumps(st))
