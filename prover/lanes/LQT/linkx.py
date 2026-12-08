# linkx.py DESIGN LO HI g c h q tl EXTRA...: like linkw.py with extra hypotheses 'a*X>=b*Y' meaning a*n_X >= b*n_Y (row and column copies)
import sys, json, time, tri, s4c_cover
from s4c import S4C
def extra(spec):
    hy = []
    for term in spec:
        l, r = term.split('>='); a, X = map(int, l.split('*')); b, Y = map(int, r.split('*'))
        hy += [({(0, X): a, (0, Y): -b}, 0), ({(X, 0): a, (Y, 0): -b}, 0)]
    return hy
if __name__ == '__main__':
    design = sys.argv[1]; lo, hi, g, c, h, q = map(int, sys.argv[2:8]); tl = float(sys.argv[8]); hy = s4c_cover.region(lo, hi) + extra(sys.argv[9:])
    t0 = time.time(); e, st, cache = tri.max_eps(S4C, hy, (g, g), c, [(h, h)], h, design, q, tl)
    print(json.dumps(dict(design=design, lo=lo, hi=hi, extra=sys.argv[9:], link=(g, c, h), q=q, emax=e, status=st, kill=(None if st in ('full', 'unknown') else int(round(e * q)) + 1), sec=round(time.time() - t0, 1))), flush=True)
