# vc.py (L-QC): vertex cover number of the off-diagonal graph for every class of the census (vectorised).
import numpy as np, itertools
def vc_all(M):
    out = np.full(len(M), 9, dtype=np.int8)
    for k in range(6, -1, -1):
        for H in itertools.combinations(range(6), k):
            bad = sum(1 << (6 * a + b) for a in range(6) for b in range(6) if a != b and a not in H and b not in H)
            out[(M & np.uint64(bad)) == 0] = k
    return out
