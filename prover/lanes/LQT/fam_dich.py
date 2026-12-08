#!/usr/bin/env python3
"""fam_dich.py (L-QT, round 4, task 1): brute-force check of the dichotomy (i), (ii) on every stored SAT model (fam_sets.jsonl, fam_inv.jsonl).
 For ALL ordered pairs of words (w, w') of the model, all rows z of A_5 and t of A_g (g a leaf) with a = w(z), c' = w'(t) leaves and a, c', g
 pairwise distinct, l = the fourth leaf, N_l = words with no cell {0,l} against u and against v:
    (i)  w(t) != g  or  w' in N_l          (ii)  w'(z) != 5  or  w in N_l.
 Also counts how often each branch occurs."""
import json, itertools, collections, fam
def inN(w, u, v, l): return all({u[y], w[y]} != {0, l} and {v[y], w[y]} != {0, l} for y in range(len(u)))
tot = collections.Counter(); models = 0
for fn in ('fam_sets.jsonl', 'fam_inv.jsonl'):
    for line in open(fn):
        r = json.loads(line)
        if 'model' not in r: continue
        W = [[int(ch) for ch in w] for w in r['model']]; u, v = W[0], W[1]; N = len(u); models += 1
        A5 = [y for y in range(N) if u[y] == v[y] == 5]; Ag = {g: [y for y in range(N) if u[y] == v[y] == g] for g in range(1, 5)}
        memo = {}
        def NL(i, l):
            if (i, l) not in memo: memo[(i, l)] = inN(W[i], u, v, l)
            return memo[(i, l)]
        for i, w in enumerate(W):
            for j, w2 in enumerate(W):
                for z in A5:
                    a = w[z]
                    if a not in (1, 2, 3, 4): continue
                    for g in range(1, 5):
                        if g == a: continue
                        for t in Ag[g]:
                            c = w2[t]
                            if c not in (1, 2, 3, 4) or c in (a, g): continue
                            l = 10 - a - g - c; b1 = (w[t] != g); n1 = NL(j, l); b2 = (w2[z] != 5); n2 = NL(i, l)
                            assert b1 or n1, ('(i) violated', fn, r.get('stages'), i, j, z, t)
                            assert b2 or n2, ('(ii) violated', fn, r.get('stages'), i, j, z, t)
                            tot['instances'] += 1; tot['(i) by w(t) != g'] += b1; tot['(i) by w\' in N_l'] += n1; tot['(ii) by w\'(z) != 5'] += b2; tot['(ii) by w in N_l'] += n2
print('models', models, dict(tot))
