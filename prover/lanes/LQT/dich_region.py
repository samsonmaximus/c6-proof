#!/usr/bin/env python3
"""dich_region.py (L-QT, round 4): thresholds and N_l instances on one region of the star with centre, and the best closing scheme.
 Region: leaves sorted, lo <= n/lam <= hi (percent), extra hypotheses 'k1*l1>=k2*l2'.   Depth 1 unless 'hand'.   Grid 1/20.
 Scheme P1(a, L):  G1(a; L) infeasible and  sum over l in L of theta_alpha(l) <= 1,  theta_alpha(l) = least K/20 at which alpha(g,c) or alpha(c,g) is
                   infeasible, {g,c} = leaves - {a,l}.
 Scheme P2(g, c, L): G2(g,c; L) infeasible and sum over l in L of theta_beta(a_l, g) <= 1,  a_l = the leaf outside {g,c,l}.
   python3 dich_region.py TL lo hi [extra ...] [hand] [norule]"""
import sys, json, itertools, os, dich
tl = float(sys.argv[1]); lo, hi = int(sys.argv[2]), int(sys.argv[3]); extra = [a for a in sys.argv[4:] if '>=' in a]; hand = 'hand' in sys.argv; rule = 'norule' not in sys.argv
kw = dict(hand=hand, minagr=rule, lo=lo, hi=hi, extra=extra); L4 = [1, 2, 3, 4]; Q = 20
def thr(kind, x, y):
    lo_, hi_ = 0, Q + 1
    while hi_ - lo_ > 1:
        K = (lo_ + hi_) // 2; r = dich.run(kind, (x, y, K, Q), tl, **kw)
        if r['result'] == 'FEASIBLE': lo_ = K
        elif r['result'] == 'INFEASIBLE': hi_ = K
        else: return None
    return hi_          # least infeasible K (Q+1 = feasible even at K = Q)
ta = {(g, c): thr('alpha', g, c) for g, c in itertools.permutations(L4, 2)}; tb = {(a, g): thr('beta', a, g) for a, g in itertools.permutations(L4, 2)}
g1 = {}; g2 = {}
for a in L4:
    oth = [l for l in L4 if l != a]
    for k in (1, 2, 3):
        for Ls in itertools.combinations(oth, k): g1[(a, Ls)] = dich.run('g1', (a,) + Ls, tl, **kw)['result']
for g, c in itertools.permutations(L4, 2):
    oth = [l for l in L4 if l not in (g, c)]
    for k in (1, 2):
        for Ls in itertools.combinations(oth, k): g2[(g, c, Ls)] = dich.run('g2', (g, c) + Ls, tl, **kw)['result']
best1 = None
for (a, Ls), res in g1.items():
    if res != 'INFEASIBLE': continue
    tot = 0; ok = True
    for l in Ls:
        g, c = [x for x in L4 if x not in (a, l)]; t = [x for x in (ta[(g, c)], ta[(c, g)]) if x is not None]
        if not t: ok = False; break
        tot += min(t)
    if ok and (best1 is None or tot < best1[0]): best1 = (tot, a, Ls)
best2 = None
for (g, c, Ls), res in g2.items():
    if res != 'INFEASIBLE': continue
    tot = 0; ok = True
    for l in Ls:
        a = [x for x in L4 if x not in (g, c, l)][0]
        if tb[(a, g)] is None: ok = False; break
        tot += tb[(a, g)]
    if ok and (best2 is None or tot < best2[0]): best2 = (tot, g, c, Ls)
out = dict(lo=lo, hi=hi, extra=extra, hand=hand, rule=rule, alpha_least_infeasible_K={'%d%d' % k: v for k, v in ta.items()}, beta_least_infeasible_K={'%d%d' % k: v for k, v in tb.items()},
           g1_infeasible=[[a, list(Ls)] for (a, Ls), r in g1.items() if r == 'INFEASIBLE'], g2_infeasible=[[g, c, list(Ls)] for (g, c, Ls), r in g2.items() if r == 'INFEASIBLE'],
           best_P1=best1, best_P2=best2, closes=bool((best1 and best1[0] <= Q) or (best2 and best2[0] <= Q)))
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dich_region.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
