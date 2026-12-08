#!/usr/bin/env python3
"""dich_scan.py (L-QT, round 4): first table for task 2.  D free on the star with centre, leaves sorted (n1 <= n2 <= n3 <= n4).
   python3 dich_scan.py TL [norule] [hand] [lo=..] [hi=..]"""
import sys, json, itertools, dich
tl = float(sys.argv[1]); rule = 'norule' not in sys.argv; hand = 'hand' in sys.argv; lo = 0; hi = 100
for a in sys.argv[2:]:
    if a.startswith('lo='): lo = int(a[3:])
    if a.startswith('hi='): hi = int(a[3:])
L4 = [1, 2, 3, 4]; kw = dict(hand=hand, minagr=rule, lo=lo, hi=hi)
def thr(kind, x, y, Q=20):
    """largest K with (kind x y K Q) FEASIBLE (bisection; monotone in K), and the D of that solution."""
    lo_, hi_ = 0, Q + 1; best = None
    while hi_ - lo_ > 1:
        K = (lo_ + hi_) // 2; r = dich.run(kind, (x, y, K, Q), tl, **kw)
        if r['result'] == 'FEASIBLE': lo_ = K; best = r
        elif r['result'] == 'INFEASIBLE': hi_ = K
        else: return ('?%d' % K, None)
    return (lo_, best)
print('rule of record:', rule, ' hand nodes:', hand, ' region n in [%d,%d]%%' % (lo, hi), flush=True)
print('alpha: w covers a row of A_g in colour c; largest K/20 such that "w leaves 5 on >= K/20 of A_5" is FEASIBLE')
for g, c in itertools.permutations(L4, 2):
    K, r = thr('alpha', g, c); print('  g=%d c=%d  max K = %s' % (g, c, K), (r or {}).get('D') and {k: v for k, v in r['D'].items() if k in ('00', '01', '02', '03', '04')}, flush=True)
print('beta: w covers a row of A_5 in colour a; largest K/20 such that "w leaves g on >= K/20 of A_g" is FEASIBLE')
for a, g in itertools.permutations(L4, 2):
    K, r = thr('beta', a, g); print('  a=%d g=%d  max K = %s' % (a, g, K), (r or {}).get('D') and {k: v for k, v in r['D'].items() if k in ('00', '01', '02', '03', '04')}, flush=True)
print('g1: w covers a row of A_5 in colour a and w in N_l for all l in L')
for a in L4:
    oth = [l for l in L4 if l != a]
    for k in (1, 2, 3):
        for Ls in itertools.combinations(oth, k):
            r = dich.run('g1', (a,) + Ls, tl, **kw); print('  a=%d L=%s  %s' % (a, Ls, r['result']), flush=True)
print('g2: w covers a row of A_g in colour c and w in N_l for all l in L')
for g, c in itertools.permutations(L4, 2):
    oth = [l for l in L4 if l not in (g, c)]
    for k in (1, 2):
        for Ls in itertools.combinations(oth, k):
            r = dich.run('g2', (g, c) + Ls, tl, **kw); print('  g=%d c=%d L=%s  %s' % (g, c, Ls, r['result']), flush=True)
