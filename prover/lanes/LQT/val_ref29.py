#!/usr/bin/env python3
"""val_ref29.py (L-QT): negative control with REF_29's explicit words (N = 156) realising the S4 design (5,1) on the 4-leaf star with
centre at D = centre 1, leaves (5,5,5,10) (in units lam/26).
 1. D of the words is computed; for every region of every cover/bundle in certs/ the hypotheses are evaluated on it: the point must lie
    in NO certified region (it is a realisable point of the S4 design, so a certificate using only that design must not contain it; ours use
    the triangle rule, but none of them reaches n/lam = 25/26 anyway).
 2. The instance of the file (root, p, six conditional q) is rebuilt in the engine with D fixed to the true matrix: must be FEASIBLE.
 3. Mixed rows that are TRUE for the stored word p (targets: every agreement class A_h, colour h; weight = floor(q * true fraction)) are
    added one at a time: must stay FEASIBLE; every cut produced is evaluated on the words (must be a true clause).
 4. For information: the true fractions of p, i.e. the values this real word contributes to links with source (A_5, colour 1)."""
import sys, json, glob, os, collections
import numpy as np
import dq
F = '/home/user/erdos811-workspace/prover/lanes/REF_29/out/S4c_51_N156_words.json'
J = json.load(open(F)); S = [tuple(s) for s in J['S']]; W = {int(k): [int(c) for c in v] for k, v in J['words'].items()}; N = len(W[0]); lam = N // 6
Dm = collections.Counter(zip(W[0], W[1])); t = sum(a == b for a, b in zip(W[0], W[1])); out = dict(N=N, lam=lam, D={'%d%d' % s: Dm[s] for s in sorted(S)}, n_over_lam=round(sum(Dm[(0, l)] for l in (1, 2, 3, 4)) / lam, 4))
# 1. membership in certified regions
inside = []; nreg = 0
for b in sorted(glob.glob('certs/*.bundle.json')):
    B = json.load(open(b))
    if sorted(tuple(s) for s in B['S']) != sorted(S): continue
    nreg += 1
    # the regions are stated for sorted leaves n_1<=..<=n_4: test every renaming of the leaves (Stab(S))
    import itertools
    for perm in itertools.permutations((1, 2, 3, 4)):
        pi = {0: 0, 5: 5, **{l: perm[l - 1] for l in (1, 2, 3, 4)}}
        Dp = {(pi[a], pi[b_]): v for (a, b_), v in Dm.items()}
        if all(sum(x * Dp.get(tuple(cell), 0) for cell, x in co) >= ka * lam for co, ka in B['hyps']): inside.append((os.path.basename(b), perm)); break
out['1 regions tested'] = nreg; out['1 regions containing the point (must be empty)'] = inside
# 2./3. the instance of the file
def build(mrow=None):
    I = dq.Inst(S, minagr=True, hyps=[({s: lam}, Dm[s]) for s in S])
    for nd in J['nodes'][1:]:
        n = I.add_cov(nd['parents'][0], tuple(nd['req'][:-1]), nd['req'][-1]); assert n == nd['id'] and I.nodes[n]['new'] == nd['new']
    if mrow: I.add_mrow(1, *mrow)
    I.finalize(); return I
exists = {0: True}; pres = {0: set(zip(W[0], W[1]))}
for nd in J['nodes'][1:]:
    ex = all(exists[P] for P in nd['parents']) and (nd['trig'] is None or tuple(nd['trig'][1]) in pres[nd['trig'][0]])
    exists[nd['id']] = ex; pres[nd['id']] = set(zip(*[W[x] for x in nd['words']])) if ex else set()
agr = lambda i, j: sum(a == b for a, b in zip(W[i], W[j]))
def eval_cuts(I):
    bad = tot = withm = 0
    for rec, sy in I.cuts:
        types, guards, hg = I.cut_clause(rec); used = set(rec['nodes']) | {I.mrows[r]['node'] for r, v in rec.get('theta', {}).items() if v}
        tot += 1; withm += any(rec.get('theta', {}).values())
        ok = any(not exists[n] for n in I.closure(list(used))) or any(tuple(int(x) for x in I.T[n][ti]) in pres[n] for n, ti in types) or any(agr(i, j) < t for i, j in guards)
        bad += not ok
    return tot, withm, bad
I = build(); res, it = I.run(tlimit=300); out['2 instance of the file, D fixed, no mixed row'] = dict(result=res, cuts_on_words=eval_cuts(I))
q = 60; p = W[2]; true = {}; r3 = []
for h in (0, 1, 2, 3, 4, 5):
    rows = [y for y in range(N) if W[0][y] == h == W[1][y]]; m = sum(1 for y in rows if p[y] != h); true['A_%d' % h] = '%d/%d' % (m, len(rows))
    a = (q * m) // len(rows); I = build(({(h, h, x): q for x in range(6) if x != h}, {(h, h): a})); res, it = I.run(tlimit=300); tot, withm, bad = eval_cuts(I)
    r3.append(dict(target='A_%d' % h, weight='%d/%d' % (a, q), result=res, cuts=tot, cuts_using_the_row=withm, cuts_false_on_words=bad))
out['3 true mixed rows on p'] = r3; out['4 rows of A_h on which the stored word p (covers A_5 in colour 1) differs from h'] = true
print(json.dumps(out, indent=1))
