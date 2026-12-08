# exact_e.py: for fixed D (S4c, tot) the largest number B of rows (in units lam/tot) of A_h on which a word covering (g,g) in colour c can differ from h ('one' design)
import sys, json, s4c, tri
tot = 1000
def B(n, g, c, h, design='one'):
    D = s4c.Dof(n, tot); hy = tri.fixD(s4c.S4C, D, tot); q = D[(h, h)]
    e, st, cache = tri.max_eps(s4c.S4C, hy, (g, g), c, [(h, h)], h, design, q, 60)
    return round(e * q), st
for n in [(50, 100, 150, 200), (30, 60, 110, 170), (100, 100, 100, 100), (20, 90, 100, 250)]:
    out = {}
    for (g, c, h) in [(1, 0, 2), (2, 0, 1), (5, 4, 1), (5, 3, 1), (5, 1, 2), (2, 3, 5), (2, 4, 5), (1, 2, 5), (3, 1, 5), (5, 0, 1), (1, 5, 2), (1, 0, 5), (3, 0, 5), (4, 0, 1), (1, 2, 3), (3, 4, 1), (3, 1, 2)]:
        out['%d%d>%d' % (g, c, h)] = B(n, g, c, h)[0]
    print(n, sum(n), json.dumps(out), flush=True)
