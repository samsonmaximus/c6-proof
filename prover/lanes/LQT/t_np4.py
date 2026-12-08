# t_np4.py: validation (a): the triangle of NOTE3 section 2 step 5 for the 4-leaf star with centre, n <= theta*k.
#   python3 t_np4.py P Q a1 a2 a3 q [design] [export]     theta = P/Q, weights a_i/q (i = 1,2,3)
import sys, json, dq, tri
P, Q, a1, a2, a3, q = map(int, sys.argv[1:7]); design = sys.argv[7] if len(sys.argv) > 7 else 'one'; ex = len(sys.argv) > 8
S = dq.star_S((1, 2, 3, 4), True)
hyps = [({(0, l): -Q for l in (1, 2, 3, 4)}, -P), ({(l, 0): -Q for l in (1, 2, 3, 4)}, -P)]
for hi in (3, 4):
    for lo in (1, 2): hyps += [({(0, hi): 1, (0, lo): -1}, 0), ({(hi, 0): 1, (lo, 0): -1}, 0)]
# (g1,c1) = (5,4), (g2,c2) = (1,3), (g3,c3) = (2,0);  T1 = A5, T2 = A1, T3 = A2
G = {1: 5, 2: 1, 3: 2}; Cc = {1: 4, 2: 3, 3: 0}; A = {1: a1, 2: a2, 3: a3}
for i in (1, 2, 3):
    j = tri.TGT[i]; name = 'np4_%d_%d_i%d' % (P, Q, i)
    rec, I = tri.run_one(S, hyps, (G[i], G[i]), Cc[i], [(G[j], G[j])], G[j], A[i], q, design, 300, export=('certs/%s.json' % name) if ex else None, name=name)
    print(json.dumps(rec), flush=True)
