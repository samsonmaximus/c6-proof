# hubs.py (L-QC): structure of the classes whose off-diagonal cells are met by two colours ("two hubs"); used for the residue.
import itertools
def hub_profile(S):
    """for a support with vertex cover number 2: (arcs between the hubs, sorted leaf types); a leaf type is a 4-letter string over
    {'-','x'}: leaf->h1, h1->leaf, leaf->h2, h2->leaf.  The hub pair is chosen to make the profile lexicographically smallest."""
    off = {(a, b) for a in range(6) for b in range(6) if a != b and S >> (6 * a + b) & 1}; best = None
    for H in itertools.combinations(range(6), 2):
        if not all(a in H or b in H for a, b in off): continue
        for h1, h2 in (H, H[::-1]):
            hh = ('x' if (h1, h2) in off else '-') + ('x' if (h2, h1) in off else '-')
            leaves = sorted(''.join('x' if e in off else '-' for e in ((l, h1), (h1, l), (l, h2), (h2, l))) for l in range(6) if l not in H)
            p = (hh, tuple(leaves))
            if best is None or p < best: best = p
    return best
