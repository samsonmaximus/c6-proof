# rshow.py (L-QR): run T(d,c2) (scheme hyps) and print the feasible solution: D and the (u,v,p)-types with their masses.
import sys, json
import rlist, rtree, rsum
idx, d, c2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); scheme = sys.argv[4]; tl = float(sys.argv[5])
e = rlist.load('all')[idx]; S = e['S']; m = e['miss'][0]; cell, c, L2, hyps = rsum.instance(S, m, d, c2, 'hand', scheme)
I = rtree.build(S, cell, c, L2, hyps); res, it = I.run(tlimit=tl); print(res)
if res == 'FEASIBLE':
    sol = I.model['sol']; D = {I.S[t]: v for t, v in sol[0].items()}
    for a in range(6): print('   ', ' '.join('%5.3f' % D[(a, b)] if (a, b) in D else '  .  ' for b in range(6)))
    by = {}
    for t, v in sol[1].items():
        tau = tuple(int(x) for x in I.T[1][t]); by.setdefault(tau[:2], []).append((tau[2], round(v, 3)))
    for s in sorted(by): print('   cell', s, 'p:', sorted(by[s]))
    M = I.model['M']
    for p in sorted(I.Q):
        if p[1] == 2: print('   supp bound Q', p, [''.join('1' if (I.Q[p] + 6 * a + b) in M else '.' for b in range(6)) for a in range(6)], 'G' if I.G[p] in M else 'sc')
