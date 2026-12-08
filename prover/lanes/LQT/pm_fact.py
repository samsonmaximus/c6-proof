#!/usr/bin/env python3
"""pm_fact.py (L-QT, round 3): brute-force test of the perfect-matching form of the hexagon condition (LEAD_PM/NOTE4.md section 1).
 Definition (direct): a rainbow hexagon = rows x, y, z and words p, q, s with the six colours p(x), p(y), q(y), q(z), s(z), s(x) pairwise distinct.
 Matching form: for rows x != y, G(x,y) = { {w(x), w(y)} : w in the family, w(x) != w(y) };  claim: a rainbow hexagon exists iff for some rows x, y, z
 there are pairwise disjoint e1 in G(x,y), e2 in G(y,z), e3 in G(z,x)  (three disjoint 2-subsets of the six colours = a perfect matching of K6).
 Random families of m words on n rows (no balance), both tests on every family; also the count of row triples carrying a hexagon must agree."""
import random, itertools, sys
def direct(W, n):
    bad = set()
    for p, q, s in itertools.product(range(len(W)), repeat=3):          # words NOT assumed distinct, rows NOT assumed distinct
        for x, y, z in itertools.product(range(n), repeat=3):
            if len({W[p][x], W[p][y], W[q][y], W[q][z], W[s][z], W[s][x]}) == 6: bad.add(frozenset((x, y, z)))
    return bad
def matching(W, n):
    G = {}
    for x in range(n):
        for y in range(n):
            if x != y: G[(x, y)] = {frozenset((w[x], w[y])) for w in W if w[x] != w[y]}
    bad = set()
    for x, y, z in itertools.permutations(range(n), 3):
        if any(not (e1 & e2) and not (e2 & e3) and not (e1 & e3) for e1 in G[(x, y)] for e2 in G[(y, z)] for e3 in G[(z, x)]): bad.add(frozenset((x, y, z)))
    return bad
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 811); tot = 0; withhex = 0
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3000):
    n = random.randint(3, 6); m = random.randint(1, 5); ncol = random.choice([6, 6, 6, 3, 4]); W = [[random.randrange(6) if random.random() < 0.8 else random.randrange(ncol) for _ in range(n)] for _ in range(m)]
    a, b = direct(W, n), matching(W, n); assert a == b, (W, a, b); assert all(len(t) == 3 for t in a); tot += 1; withhex += bool(a)
print('families tested', tot, 'with a rainbow hexagon', withhex, 'without', tot - withhex, ': the two forms agree on the set of row triples every time')
