#!/usr/bin/env python3
"""The near-split colouring of Corollary 1.4 (sharpness).

    python3 nearsplit.py d  >  colouring.txt      (then:  ./rc6 count < colouring.txt)

V = X u Y with |X| = 3d, |Y| = 3d+1.  Colours 0,1,2 are used inside X and inside Y, colours 3,4,5
between X and Y.  Every colour class has minimum degree at least d-1, and there is no rainbow
6-cycle (a 6-cycle crosses between X and Y an even number of times, a rainbow one would cross
exactly three times).  The output format is the one read by rc6.c.
"""
import sys


def one_factorization(m):            # m even: m-1 perfect matchings of K_m (round robin)
    out = []
    for r in range(m - 1):
        M = [(m - 1, r)]
        for k in range(1, m // 2):
            M.append(((r + k) % (m - 1), (r - k) % (m - 1)))
        out.append(M)
    return out


def distance_classes(m):             # m odd: the (m-1)/2 distance graphs of Z_m, each 2-regular
    return [[(i, (i + k) % m) for i in range(m)] for k in range(1, (m - 1) // 2 + 1)]


def build(d):
    n, a = 6 * d + 1, 3 * d
    X, Y = list(range(a)), list(range(a, n))
    col = [[-1] * n for _ in range(n)]

    def put(u, v, c):
        assert u != v and col[u][v] == -1
        col[u][v] = col[v][u] = c

    def inside(V, counts):           # counts[c] factors (matchings or 2-factors) for colour c
        m = len(V)
        pieces = one_factorization(m) if m % 2 == 0 else distance_classes(m)
        assert sum(counts) == len(pieces)
        i = 0
        for c in range(3):
            for _ in range(counts[c]):
                for (p, q) in pieces[i]:
                    put(V[p], V[q], c)
                i += 1

    if d % 2 == 0:                   # |X| even, |Y| odd
        inside(X, (d - 1, d, d)); inside(Y, (d // 2, d // 2, d // 2))
    else:                            # |X| odd, |Y| even
        inside(X, ((d - 1) // 2, (d - 1) // 2, (d + 1) // 2)); inside(Y, (d, d, d))
    b = 3 * d + 1
    for i in range(a):               # across: (i + j) mod (3d+1), cut into three intervals
        for j in range(b):
            p = (i + j) % b
            put(X[i], Y[j], 3 + (0 if p < d else 1 if p < 2 * d else 2))
    return n, col


if __name__ == "__main__":
    d = int(sys.argv[1])
    n, col = build(d)
    print(n)
    for row in col:
        print(" ".join(map(str, row)))
