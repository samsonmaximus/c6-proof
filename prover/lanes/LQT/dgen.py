# dgen.py (L-QT): integer matrices D with a given support S and equal line sums (sums of permutation matrices inside S).
import itertools, random
def matchings(S):
    S = set(S); return [p for p in itertools.permutations(range(6)) if all((a, p[a]) in S for a in range(6))]
def central(S):
    """every perfect matching of S once (all cells that lie on a matching are positive)."""
    M = matchings(S); D = {s: 0 for s in S}
    for p in M:
        for a in range(6): D[(a, p[a])] += 1
    assert all(v > 0 for v in D.values()), 'a cell of S lies on no perfect matching: S is not the support of any D'
    return D, len(M)
def rand(S, rnd, heavy=None, wmax=6):
    """random positive combination; `heavy`: weight multiplier for the identity matching (agreement-heavy D)."""
    M = matchings(S); D = {s: 0 for s in S}; tot = 0
    for p in M:
        w = rnd.randint(1, wmax) * (heavy if (heavy and p == tuple(range(6))) else 1); tot += w
        for a in range(6): D[(a, p[a])] += w
    return D, tot
def dstr(D): return ','.join('%d%d=%d' % (a, b, v) for (a, b), v in sorted(D.items()))
if __name__ == '__main__':
    import sys, dq
    S = dq.parse_S(sys.argv[1]); D, tot = central(S); print(dstr(D), tot, len(matchings(S)))
