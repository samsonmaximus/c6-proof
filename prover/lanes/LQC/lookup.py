# lookup.py (L-QC): status of a list of supports in the cover runs (class index via the canonical form).
import numpy as np, json, sys, os
import cq, symcanon
def load():
    A = np.fromfile('classb_all.bin', dtype=np.uint64); M = A & np.uint64((1 << 36) - 1)
    return M, {int(m): i for i, m in enumerate(M)}, ((A >> np.uint64(40)) & np.uint64(15)).astype(int), ((A >> np.uint64(44)) & np.uint64(1)).astype(bool)
def merged_status(tags):
    """>0 covered by a cube of some run, -1 FEASIBLE at depth 1 in some run, -2 unknown, 0 open (covered wins, then feasible)."""
    st = None
    for t in tags:
        s = np.load('state_%s/status.npy' % t)
        if st is None: st = np.zeros(len(s), dtype=np.int32)
        st[(st == 0) & (s == -2)] = -2; st[(st <= 0) & (st != -1) & (s == -1)] = -1; st[s > 0] = 1
    return st
