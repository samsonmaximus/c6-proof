#!/usr/bin/env python3
"""wcheck.py (L-QD): brute-force check of an explicit word realisation of an instance (no engine code).
   python3 wcheck.py words.json
 Checks: equal length N = 6k and balance of every word; supp D_uv = S exactly; for every node (in order): the node EXISTS iff
 its parents exist and its trigger type is present in the parent; an existing node must have its new word given and a row
 of its requirement type; a non-existing node needs nothing;  for every existing node: no rainbow hexagon on any triple of
 its words (search over triples of rows, by distinct row types), and for every pair of its words other than (u,v):
 sc or agr >= agr(u,v)  (if minagr)."""
import sys, json, itertools
import numpy as np
def sc(sup):
    for B in itertools.combinations(range(6), 3):
        if all((a in B) == (b in B) for a, b in sup) or all((a in B) != (b in B) for a, b in sup): return True
    return False
def hexagon(p, q, s):
    """rows x,y,z with p(x),p(y),q(y),q(z),s(z),s(x) all distinct?  (types of rows suffice)"""
    T = np.array(sorted(set(zip(p, q, s))), dtype=np.int64); m = len(T)
    P, Q, S_ = T[:, 0], T[:, 1], T[:, 2]
    # x: (P[x], S[x]) with P != S ; y: (P[y], Q[y]) ; z: (Q[z], S[z])
    for x in range(m):
        if P[x] == S_[x]: continue
        used0 = {int(P[x]), int(S_[x])}
        ys = [y for y in range(m) if P[y] != Q[y] and not ({int(P[y]), int(Q[y])} & used0)]
        for y in ys:
            used1 = used0 | {int(P[y]), int(Q[y])}
            for z in range(m):
                if Q[z] != S_[z] and not ({int(Q[z]), int(S_[z])} & used1): return (tuple(T[x]), tuple(T[y]), tuple(T[z]))
    return None
def check(J, verbose=True):
    S = {tuple(s) for s in J['S']}; W = {int(k): [int(c) for c in v] for k, v in J['words'].items()}; N = len(W[0]); k = N // 6; assert N == 6 * k
    for w, v in W.items(): assert len(v) == N and all(v.count(c) == k for c in range(6)), 'balance %d' % w
    assert set(zip(W[0], W[1])) == S, 'support'
    t = sum(a == b for a, b in zip(W[0], W[1])); exists = {0: True}; rep = dict(N=N, t=t, nodes_existing=0, nodes_absent=0, triples=0, pairs=0, pair_agr_min=None, nonsc_pairs=0)
    donet = set(); donep = set()
    for nd in J['nodes'][1:]:
        n = nd['id']; ex = all(exists[P] for P in nd['parents'])
        if ex and nd['trig']:
            P, sig = nd['trig']; pw = J['nodes'][P]['words']; ex = tuple(sig) in set(zip(*[W[x] for x in pw]))
        exists[n] = ex
        if not ex: rep['nodes_absent'] += 1; continue
        rep['nodes_existing'] += 1
        for x in nd['words']: assert x in W, 'word %d of existing node %d missing' % (x, n)
        if nd['req']: assert tuple(nd['req']) in set(zip(*[W[x] for x in nd['words']])), 'requirement of node %d' % n
        for tr in itertools.combinations(nd['words'], 3):
            if tr in donet: continue
            donet.add(tr); rep['triples'] += 1
            for perm in itertools.permutations(tr):
                h = hexagon(W[perm[0]], W[perm[1]], W[perm[2]]); assert h is None, ('hexagon', perm, h)
        if J['minagr']:
            for pr in itertools.combinations(nd['words'], 2):
                if pr == (0, 1) or pr in donep: continue
                donep.add(pr); rep['pairs'] += 1; a = sum(x == y for x, y in zip(W[pr[0]], W[pr[1]])); s = sc(set(zip(W[pr[0]], W[pr[1]])))
                assert s or a >= t, ('min-agreement', pr, a, t)
                if not s: rep['nonsc_pairs'] += 1; rep['pair_agr_min'] = a if rep['pair_agr_min'] is None else min(a, rep['pair_agr_min'])
    return rep
if __name__ == '__main__':
    J = json.load(open(sys.argv[1])); print(json.dumps(check(J)))
