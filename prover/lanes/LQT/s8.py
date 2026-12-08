# s8.py (L-QT): sample support 8.  Off-diagonal graph = path 2-1-0-3; colours 4, 5 pinned.
#   D(1,2) = D(2,1) = a,  D(0,3) = D(3,0) = b,  D(0,1) = D(1,0) = c;  D(0,0) = T-b-c, D(1,1) = T-a-c, D(2,2) = T-a, D(3,3) = T-b, D(4,4) = D(5,5) = T.
import dq
ROWS = '11.1../111.../.11.../1..1../....1./.....1'; S8 = sorted(dq.parse_S(ROWS))
def Dof(a, b, c, T):
    D = {(1, 2): a, (2, 1): a, (0, 3): b, (3, 0): b, (0, 1): c, (1, 0): c, (0, 0): T - b - c, (1, 1): T - a - c, (2, 2): T - a, (3, 3): T - b, (4, 4): T, (5, 5): T}
    assert all(v > 0 for v in D.values()) and set(D) == set(S8); return D
def fix(a, b, c, T): return [({s: T}, v) for s, v in sorted(Dof(a, b, c, T).items())]
def abc(spec):
    """hypotheses 'ka*a+kb*b+kc*c>=K' (percent of lam), written on the cells (1,2), (0,3), (0,1) (and their transposes, for the swap symmetry)."""
    hy = []
    for term in spec:
        l, r = term.split('>='); co = {}; co2 = {}
        for t in l.split('+'):
            k, x = t.split('*'); cell = {'a': (1, 2), 'b': (0, 3), 'c': (0, 1)}[x]; co[cell] = co.get(cell, 0) + int(k) * 100; co2[cell[::-1]] = co2.get(cell[::-1], 0) + int(k) * 100
        hy += [(co, int(r)), (co2, int(r))]
    return hy
