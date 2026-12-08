# rsum.py (L-QR): the "two smallest sums" scheme for a support with exactly one missing diagonal colour m.
#   s_l := D(m,l) + D(l,m)  (l != m; absent cells count 0).   For an ordered pair (d, c2) of colours != m:
#   instance T(d,c2):  hypotheses  s_d <= s_g and s_c2 <= s_g  for the three colours g outside {m, d, c2};
#                      level 1: p covers a (d,d)-row in colour c2;  level 2 ('hand'): for g outside {m,d,c2} and c3 outside {m,d,c2,g}:
#                      IF a row of (u,v,p)-type (g,g,g) exists, q covers one such row in colour c3.
#   python3 rsum.py IDX d c2 tl [l2=hand|ggg] [export]
#   python3 rsum.py IDX orbits            -> the unordered pairs {d,c2} up to the stabiliser of S
import sys, json, itertools
import rlist, rtree
def sumhyps(S, m, small, others):
    hyps = []
    for x in small:
        for g in others:
            co = {}
            for s, sg in (((m, g), 1), ((g, m), 1), ((m, x), -1), ((x, m), -1)):
                if s in S: co[s] = co.get(s, 0) + sg
            if not any(v < 0 for v in co.values()): continue            # s_x = 0: trivially true
            if not any(v > 0 for v in co.values()): raise ValueError('contradictory: s_%d <= s_%d = 0' % (x, g))
            hyps.append((co, 0))
    return hyps
def diaghyps(S, m, big, others):
    """D(x,x) >= D(g,g) for x in big, g in others (cells outside S count 0)."""
    hyps = []
    for x in big:
        for g in others:
            if (g, g) not in S: continue                               # D(g,g) = 0: trivially true
            if (x, x) not in S: raise ValueError('contradictory: 0 = D(%d,%d) >= D(%d,%d)' % (x, x, g, g))
            hyps.append(({(x, x): 1, (g, g): -1}, 0))
    return hyps
def pair_orbits(S, m, scheme='sum'):
    """orbits of unordered pairs under the stabiliser of S: pairs of colours != m (sum scheme) or of diagonal colours (diag scheme)."""
    G = rtree.stab(S); cols = [x for x in range(6) if x != m] if scheme == 'sum' else rlist.active(S) if scheme == 'act' else [x for x in range(6) if (x, x) in S]; seen = set(); out = []
    for P in itertools.combinations(cols, 2):
        if P in seen: continue
        orb = {tuple(sorted((pi[P[0]], pi[P[1]]))) for pi, sw in G}; seen |= orb; out.append((P, sorted(orb)))
    return out
def instance(S, m, d, c2, l2='hand', scheme='sum'):
    others = [g for g in range(6) if g not in (m, d, c2)] if scheme == 'sum' else [g for g in (rlist.active(S) if scheme == 'act' else range(6)) if g not in (d, c2) and (g, g) in S]     # scheme 'act' (round 3): only the active colours are compared
    return (d, d), c2, rtree.l2_default(S, (d, d), c2, l2), (sumhyps if scheme == 'sum' else diaghyps)(S, m, [d, c2], others)
if __name__ == '__main__':
    idx = int(sys.argv[1]); e = rlist.load('all')[idx]; S = e['S']; assert len(e['miss']) == 1; m = e['miss'][0]
    if sys.argv[2] == 'orbits':
        for P, orb in pair_orbits(S, m): print(P, orb)
        sys.exit()
    d, c2, tl = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); l2 = 'hand'; scheme = 'sum'
    for a in sys.argv[5:]:
        if a.startswith('l2='): l2 = a[3:]
        if a.startswith('scheme='): scheme = a[7:]
    try: cell, c, L2, hyps = instance(S, m, d, c2, l2, scheme)
    except ValueError as ex: print(json.dumps(dict(tag='r%d_sum_%d%d' % (idx, d, c2), result='EMPTY-REGION', why=str(ex)))); sys.exit()
    tag = 'r%d_%s_%d%d_%s' % (idx, scheme, d, c2, l2)
    rec, I = rtree.run(S, cell, c, L2, hyps, tl, tag, export=('certs/%s.json' % tag) if 'export' in sys.argv else None, verbose=0)
    rec.pop('l2'); rec.pop('hyps'); print(json.dumps(rec), flush=True)
