#!/usr/bin/env python3
"""polyv.py (L-QT, round 2): exact vertices of a region of D-space (no engine code; Fractions only).
  K = { D in R^S : D(s) >= 0, every row sum and every column sum of D equals 1 (lambda = 1), sum_s co_h(s) D(s) >= kappa_h for each hypothesis }.
K is a bounded polytope (0 <= D <= 1).  vertices(S, hyps) returns all its vertices as dicts {cell: Fraction} (empty list: K is empty).
A linear form is >= 0 on K iff it is >= 0 at every vertex.  Method: every vertex is the unique solution of the equalities together with d of the
inequalities made tight (d = |S| - rank of the equalities); all such choices are enumerated and solved by exact Gaussian elimination."""
import itertools
from fractions import Fraction as Fr

def solve(rows, n):
    """rows: list of (coef list length n, rhs).  Returns the unique solution or None (inconsistent or not unique)."""
    A = [[Fr(x) for x in r] + [Fr(b)] for r, b in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; inv = 1 / A[r][c]; A[r] = [x * inv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
    if any(all(x == 0 for x in row[:-1]) and row[-1] != 0 for row in A): return None
    if len(piv) < n: return None
    return [A[i][-1] for i in range(n)]

def rank(rows, n):
    A = [[Fr(x) for x in r] for r, b in rows]; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for i in range(r + 1, len(A)):
            if A[i][c] != 0:
                f = A[i][c] / A[r][c]; A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r

def vertices(S, hyps):
    """S: list of cells; hyps: list of ({cell: int}, kappa) meaning sum co*D >= kappa*lambda.  lambda = 1."""
    S = [tuple(s) for s in S]; n = len(S); ix = {s: i for i, s in enumerate(S)}; eqs = []
    for a in range(6):
        eqs.append(([1 if s[0] == a else 0 for s in S], 1)); eqs.append(([1 if s[1] == a else 0 for s in S], 1))
    ineq = [([1 if j == i else 0 for j in range(n)], 0) for i in range(n)]
    for co, ka in hyps:
        v = [0] * n
        for s, x in co.items(): v[ix[tuple(s)]] += x
        ineq.append((v, ka))
    d = n - rank(eqs, n); out = {}
    for tight in itertools.combinations(range(len(ineq)), d):
        x = solve(eqs + [ineq[i] for i in tight], n)
        if x is None: continue
        if all(sum(c * y for c, y in zip(v, x)) >= ka for v, ka in ineq): out[tuple(x)] = None
    return [dict(zip(S, x)) for x in out], d

def minval(V, form, lam=0):
    """minimum over the vertices of sum form[cell]*D(cell) + lam (lambda = 1)."""
    return min(sum(Fr(c) * v[tuple(s)] for s, c in form.items()) + lam for v in V)

if __name__ == '__main__':
    import s8, time
    t0 = time.time(); V, d = vertices(s8.S8, s8.abc(['2*a+2*b+2*c>=55']) + [({(3, 3): 1, (1, 1): -1}, 0)]); print(len(V), 'vertices, dim', d, round(time.time() - t0, 2), 's')
    for v in V[:6]: print({'%d%d' % k: str(x) for k, x in v.items() if k in ((1, 2), (0, 3), (0, 1))})
