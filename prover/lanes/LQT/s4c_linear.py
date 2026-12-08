#!/usr/bin/env python3
"""s4c_linear.py (L-QT, round 2, task 3): ONE triangle certificate with thresholds linear in D for the 4-leaf star with centre.
 Region: n_1 <= n_2 <= n_3 <= n_4, n <= THETA% of lam.  Triangle (1,0,5,4,2,3), classes A_1, A_5, A_2, design one.
 Thresholds: link i has the row  q*mu_w(target rows with w != g) - k_i * n >= 0  with n = sum_l D(0,l)  (k_i found by bisection, D free in the region).
 Lower bounds of the target classes on the region: D(2,2) >= (1 - THETA/300) lam (n_2 <= n/3), D(1,1) >= (1 - THETA/400) lam (n_1 <= n/4), D(5,5) = lam.
   python3 s4c_linear.py THETA [q]"""
import sys, json, os, time
import dq, tri, s4c_cover, tqbundle
from s4c import S4C
theta = int(sys.argv[1]); q = int(sys.argv[2]) if len(sys.argv) > 2 else 100; col = s4c_cover.COL; hy = s4c_cover.region(0, theta)
g = {1: col[0], 2: col[2], 3: col[4]}; c = {1: col[1], 2: col[3], 3: col[5]}; nform = {(0, l): 1 for l in (1, 2, 3, 4)}
def inst(i, k, export=None):
    j = tri.TGT[i]; I = dq.Inst(S4C, minagr=True, hyps=hy); n = I.add_cov(0, (g[i], g[i]), c[i])
    I.add_mrow(n, {(g[j], g[j], x): q for x in range(6) if x != g[j]}, {s: k for s in nform}); I.finalize(); res, it = I.run(tlimit=120)
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name=os.path.basename(export))
    return res
K = {}
for i in (1, 2, 3):
    lo, hi = 0, 2 * q                      # smallest k with INFEASIBLE
    assert inst(i, hi) == 'INFEASIBLE'
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if inst(i, mid) == 'INFEASIBLE': hi = mid
        else: lo = mid
    K[i] = hi
# lower bounds m_i/M of the target classes: targets T3 = A_2 (link 1), T1 = A_1 (link 2), T2 = A_5 (link 3)
M = 1200; m = {1: M - 4 * theta, 2: M - 3 * theta, 3: M}           # D22 >= 1 - theta/300, D11 >= 1 - theta/400, D55 = 1
name = 'S4c_linear_n00_%02d' % theta; insts = []
for i in (1, 2, 3):
    f = '%s_i%d_%d%d.json' % (name, i, g[i], g[i]); assert inst(i, K[i], os.path.join('certs', f)) == 'INFEASIBLE'; insts.append(dict(i=i, cell=[g[i], g[i]], cert=f, design='one'))
B = dict(name=name, kind='triangle_linear', S=[list(s) for s in sorted(S4C)], hyps=[[[[list(k), v] for k, v in co.items()], ka] for co, ka in hy], classes=[[[g[1], g[1]]], [[g[2], g[2]]], [[g[3], g[3]]]], colours=list(col), q=q,
         links=[dict(i=i, type='L', form=[[list(s), K[i]] for s in sorted(nform)], m=m[i], M=M, pos_cell=[0, 1]) for i in (1, 2, 3)], instances=insts,
         statement='4-leaf star with centre; region n_1<=n_2<=n_3<=n_4, n <= %d%% of lam; thresholds k_i*n/q rows with k = %s, q = %d (n = total leaf mass); design one' % (theta, [K[1], K[2], K[3]], q))
p = os.path.join('certs', name + '.bundle.json'); json.dump(B, open(p, 'w'))
val = sum(K[i] * M / m[i] for i in (1, 2, 3)) * theta / 100
print(json.dumps(dict(theta=theta, q=q, k=K, sum_at_top=round(val, 3), needs='<= %d' % q)), flush=True)
try: r = tqbundle.check_linear(p, '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/ver'); print(r['verdict'], r['region_vertices'], 'vertices')
except AssertionError as ex: print('REJECTED:', ex)
