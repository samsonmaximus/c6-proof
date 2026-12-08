#!/usr/bin/env python3
"""Independent recount of Lemma 11.1 (the split-compatible supports).

A set Q of cells of a 6x6 table is in the family Q of Section 8 if it lies in a mask
(B x B  u  B^c x B^c, or B x B^c  u  B^c x B, for a 3-set B of colours) and its two 3x3 blocks
in that mask are non-empty unions of 3x3 permutation matrices.  The group Gamma = S_6 x Z_2
(rename colours, transpose) acts on these sets.  The lemma says: 175 orbits; the number cs(Q)
of common splits is 10 on one orbit, 4 on three, 2 on six and 1 on 165 (62 non-forcing, 103
forcing).  This script recomputes all of that from the definitions in about a minute.
"""
from itertools import combinations, permutations

C = range(6)
PERMS = list(permutations(C))


def three_by_three_unions(rows, cols):
    """All non-empty unions of permutation matrices between two 3-sets."""
    ps = [frozenset(zip(rows, p)) for p in permutations(cols)]
    out = set()
    for k in range(1, 7):
        for sub in combinations(ps, k):
            out.add(frozenset().union(*sub))
    return out


def masks(B):
    Bc = tuple(c for c in C if c not in B)
    inside = frozenset((a, b) for a in C for b in C if (a in B) == (b in B))
    across = frozenset((a, b) for a in C for b in C if (a in B) != (b in B))
    return Bc, inside, across


family = set()
for B in combinations(C, 3):
    Bc, _, _ = masks(B)
    for X1 in three_by_three_unions(B, B):            # mask B x B u B^c x B^c
        for X2 in three_by_three_unions(Bc, Bc):
            family.add(X1 | X2)
    for X1 in three_by_three_unions(B, Bc):           # mask B x B^c u B^c x B
        for X2 in three_by_three_unions(Bc, B):
            family.add(X1 | X2)


def images(Q):
    for p in PERMS:
        yield tuple(sorted((p[a], p[b]) for a, b in Q))
        yield tuple(sorted((p[b], p[a]) for a, b in Q))


def canon(Q):
    return min(images(Q))


def cs(Q):
    n = 0
    for B in combinations(C, 3):
        if 0 not in B:
            continue                                   # one representative of {B, B^c}
        _, inside, across = masks(B)
        if Q <= inside or Q <= across:
            n += 1
    return n


def cycle_type(p):
    seen, t = set(), []
    for a in C:
        if a in seen:
            continue
        k, b = 0, a
        while b not in seen:
            seen.add(b); b = p[b]; k += 1
        t.append(k)
    return tuple(sorted(t, reverse=True))


FORCING_PERMS = [p for p in PERMS if cycle_type(p) in ((6,), (3, 3))]


def forcing(Q):
    return any(all((a, p[a]) in Q for a in C) for p in FORCING_PERMS)


orbits = {}
for Q in family:
    orbits.setdefault(canon(Q), Q)
print("sets in the family:", len(family))
print("Gamma-orbits:", len(orbits))
tally = {}
for Q in orbits.values():
    k = (cs(Q), forcing(Q))
    tally[k] = tally.get(k, 0) + 1
for k in sorted(tally, reverse=True):
    print("  cs = %2d  %-11s orbits: %d" % (k[0], "forcing" if k[1] else "non-forcing", tally[k]))
expected = {(10, False): 1, (4, False): 3, (2, False): 6, (1, False): 62, (1, True): 103}
print("agrees with Lemma 11.1:", tally == expected)
