#!/usr/bin/env python3
"""fam_bf.py (L-QT, round 3): brute-force checks of a decoded family; no CNF, no solver.  TWO programs for the hexagon condition:
 check_A  direct definition: words p, q, s and rows x, y, z with p(x), p(y), q(y), q(z), s(z), s(x) pairwise distinct (pruned enumeration);
 check_B  pair-support form: three words i, j, l and cells (a,f) of D_il, (b,c) of D_ij, (d,e) of D_jl with a..f pairwise distinct.
 Also: balance, the table of (u,v), covering (full) or a requirement list, and the rule of record on every pair (variant R)."""
import itertools
MASKS = []
for B in itertools.combinations(range(6), 3):
    if 0 in B: MASKS += [{(a, b) for a in range(6) for b in range(6) if (a in B) == (b in B)}, {(a, b) for a in range(6) for b in range(6) if (a in B) != (b in B)}]
def table(u, v):
    D = [[0] * 6 for _ in range(6)]
    for a, b in zip(u, v): D[a][b] += 1
    return D
def balanced(W): N = len(W[0]); return all(len(w) == N and all(w.count(c) == N // 6 for c in range(6)) for w in W)
def covering(W): return all(len({w[x] for w in W}) == 6 for x in range(len(W[0])))
def uncovered(W): return [(x, c) for x in range(len(W[0])) for c in range(6) if all(w[x] != c for w in W)]
def check_A(W):
    """returns None or a hexagon (p,q,s,x,y,z)."""
    N = len(W[0]); m = len(W)
    for p in range(m):
        P = W[p]
        for x in range(N):
            for y in range(N):
                if P[x] == P[y]: continue
                for q in range(m):
                    Q = W[q]
                    if Q[y] in (P[x], P[y]): continue
                    for z in range(N):
                        if Q[z] in (P[x], P[y], Q[y]): continue
                        used = {P[x], P[y], Q[y], Q[z]}
                        for s in range(m):
                            S = W[s]
                            if S[z] not in used and S[x] not in used and S[z] != S[x]: return (p, q, s, x, y, z)
    return None
def check_B(W):
    m = len(W); N = len(W[0]); sup = {}
    for i in range(m):
        for j in range(m):
            if i != j: sup[(i, j)] = {(W[i][x], W[j][x]) for x in range(N)}
    for i, j, l in itertools.permutations(range(m), 3):
        if not (i < j and i < l): continue
        for (a, f) in sup[(i, l)]:
            if a == f: continue
            for (b, c) in sup[(i, j)]:
                if len({a, f, b, c}) < 4: continue
                for (d, e) in sup[(j, l)]:
                    if len({a, f, b, c, d, e}) == 6: return (i, j, l, (a, f), (b, c), (d, e))
    return None
def rule(W, skip=(0, 1)):
    """every pair except `skip` is sc or agrees on at least agr(W[skip]) rows; returns list of violating pairs."""
    N = len(W[0]); t = sum(1 for x in range(N) if W[skip[0]][x] == W[skip[1]][x]); bad = []
    for i, j in itertools.combinations(range(len(W)), 2):
        if (i, j) == tuple(skip): continue
        s = {(W[i][x], W[j][x]) for x in range(N)}; agr = sum(1 for x in range(N) if W[i][x] == W[j][x])
        if agr < t and not any(s <= M for M in MASKS): bad.append((i, j, agr))
    return bad
def full_check(words, D, variant, reqs=None, cover='full'):
    W = [[int(c) for c in w] for w in words]; out = dict(balanced=balanced(W), table_ok=(table(W[0], W[1]) == D))
    if cover == 'full': out['covering'] = covering(W)
    else:
        u, v = W[0], W[1]; okr = True
        for i, rq in enumerate(reqs):
            rows = [x for x in range(len(u)) if (u[x], v[x]) == tuple(rq[0])]
            if len(rq) > 2: rows = [rows[rq[2]]]
            okr = okr and any(W[2 + i][x] == rq[1] for x in rows)
        out['requirements'] = okr
    a, b = check_A(W), check_B(W); out['hexagon_A'] = a; out['hexagon_B'] = b
    if variant == 'R': out['rule_violations'] = rule(W)
    out['ok'] = out['balanced'] and out['table_ok'] and out.get('covering', True) and out.get('requirements', True) and a is None and b is None and not out.get('rule_violations')
    return out
