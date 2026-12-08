#!/usr/bin/env python3
"""val_wrong.py (L-QT): negative control (d) at ENGINE level, on a real covering RF family (the full split family at N = 12).
 A pair (u,v) of the family, S = supp D_uv, D fixed to the true matrix; a triangle with classes = cells of S.
 From the words:  m_i(x) = min over family words w with w(x) = c_i of the fraction of T_j where w != g_j.
 VALID weights (sum <= 1): by Corollary 1.3 some (i, x) has m_i(x) >= alpha_i; the instance (i, cell of x) is then realised by
   the family, so the engine must answer FEASIBLE for it  ->  the bundle can never be "all infeasible".
 WRONG weights (sum > 1): alpha_i := (max_x m_i(x)) + 1/q for every i (no row of the family satisfies any link).  If the engine answers
   INFEASIBLE for every instance, it has "excluded" a pair of a real covering RF family: an unsound kill.  It is flagged
   (1) by tqbundle.py (weights with sum > q are rejected) and (2) by this script (the family exists).
   python3 val_wrong.py [ntri] [seed]"""
import sys, json, random, collections, itertools
import numpy as np
import dq, tri, val_sem
ntri = int(sys.argv[1]) if len(sys.argv) > 1 else 12; rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5); q = 12
F = val_sem.Fam(val_sem.split_family(12, rnd)); stat = collections.Counter(); examples = []
done = 0
while done < ntri:
    u, v = rnd.sample(range(F.m), 2); cells = collections.defaultdict(list)
    for x in range(F.N): cells[(int(F.W[u, x]), int(F.W[v, x]))].append(x)
    S = sorted(cells); D = {s: len(cells[s]) for s in S}; arr = rnd.choice(val_sem.ARR); T = [rnd.choice(S) for _ in range(3)]
    Ts = [np.array(cells[t]) for t in T]; ms = F.mins(Ts, arr)
    mx = [float(m.max()) for m in ms]; avg = [float(m.mean()) for m in ms]
    if sum(mx) + 3.0 / q > 2.0: continue                         # keep cases where the wrong weights are not absurdly large
    done += 1; g = (arr[0], arr[2], arr[4]); c = (arr[1], arr[3], arr[5]); hy = tri.fixD(S, D, 2)
    # valid weights: alpha proportional to the averages, rounded down to the grid (sum <= 1)
    a_ok = [int(np.floor(q * avg[i] / max(sum(avg), 1.0))) for i in range(3)]; assert sum(a_ok) <= q
    res_ok = []; res_bad = []; a_bad = [int(np.floor(q * mx[i] + 1e-9)) + 1 for i in range(3)]
    for i in range(3):
        j = val_sem.TGT[i]
        r, I = tri.run_one(S, hy, T[i], c[i], [T[j]], g[j], a_ok[i], q, 'one', 60); res_ok.append(r['result'])
        if a_bad[i] > q: res_bad.append('INFEASIBLE (weight > 1)')
        else: r, I = tri.run_one(S, hy, T[i], c[i], [T[j]], g[j], a_bad[i], q, 'one', 60); res_bad.append(r['result'])
    real_ok = [bool((ms[i] >= a_ok[i] / q - 1e-12).any()) for i in range(3)]
    stat['triangles'] += 1
    stat['valid weights: a link is realised by the family (Cor 1.3)'] += any(real_ok)
    stat['valid weights: engine INFEASIBLE on a realised instance (must be 0)'] += sum(1 for i in range(3) if real_ok[i] and res_ok[i] == 'INFEASIBLE')
    stat['valid weights: all three instances INFEASIBLE (must be 0)'] += all(r == 'INFEASIBLE' for r in res_ok)
    kill = all(r.startswith('INFEASIBLE') for r in res_bad); stat['wrong weights (sum > 1): engine "kills" the real pair'] += kill
    if kill and len(examples) < 3: examples.append(dict(S=[list(s) for s in S], D={'%d%d' % s: D[s] for s in S}, classes=[list(t) for t in T], colours=list(arr), wrong_weights=a_bad, q=q, u=''.join(map(str, F.W[u])), v=''.join(map(str, F.W[v]))))
print(json.dumps(dict(family='full split family N=12 (16200 words)', **stat, examples_of_unsound_kills=examples), indent=1))
