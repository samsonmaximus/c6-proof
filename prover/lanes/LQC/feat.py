# feat.py (L-QC): simple graph features of a class (b) support (off-diagonal digraph on the colours).
def feats(S):
    off = [(a, b) for a in range(6) for b in range(6) if a != b and S >> (6 * a + b) & 1]
    out = [sum(1 for x, y in off if x == a) for a in range(6)]; inn = [sum(1 for x, y in off if y == a) for a in range(6)]
    pinned = sum(1 for a in range(6) if out[a] == 0 and inn[a] == 0)                 # colour with D(a,a) = lambda
    leaf11 = [a for a in range(6) if out[a] == 1 and inn[a] == 1]                     # one arc out, one arc in
    pend = [a for a in leaf11 if any((a, h) in off and (h, a) in off for h in range(6))]   # ... to and from the same colour (pendant 2-cycle)
    return dict(arcs=len(off), pinned=pinned, leaf11=len(leaf11), pendant=len(pend), mindeg=min(o + i for o, i in zip(out, inn) if o + i > 0) if off else 0)
import itertools
def vcover(S):
    """minimum number of colours meeting every off-diagonal cell (vertex cover number of the underlying graph)."""
    off = [(a, b) for a in range(6) for b in range(6) if a != b and S >> (6 * a + b) & 1]
    for k in range(7):
        for H in itertools.combinations(range(6), k):
            if all(a in H or b in H for a, b in off): return k
def underlying_edges(S): return len({frozenset((a, b)) for a in range(6) for b in range(6) if a != b and S >> (6 * a + b) & 1})
def has_pendant_pair(S):
    """two colours l, l' each with exactly one arc out and one arc in."""
    return feats(S)['leaf11'] >= 2
