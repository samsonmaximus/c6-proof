#!/usr/bin/env python3
"""famtest.py (L-QC): real-family test of the cube list (validation (ii), second part).   python3 famtest.py TAG [TAG ...]
For each of the 116 RF families of LQB/data/models (unbalanced worlds padded to balanced words): is it covering; its non-sc
pairs; the non-sc pairs of MINIMUM agreement; for each such pair with all six diagonal cells the class of its support in the
census and the status of that class in the cover runs.  The depth-1 design uses covering only for the labels (a,b,c) with (a,b) in S.  An RF family that has a word for every such
label ("depth-1 complete") and whose pair of record has a support inside a certified cube would contradict CPROOF section 0.  (The cut clauses themselves are tested on these families
by cutval.py.)"""
import sys, json, glob, itertools, collections, os
import numpy as np
import lookup, cq, symcanon
def is_sc(sup): return any(all((a in B) == (b in B) for a, b in sup) or all((a in B) != (b in B) for a, b in sup) for B in itertools.combinations(range(6), 3))
M, idx, sh, fo = lookup.load(); st = lookup.merged_status(sys.argv[1:]); G = cq.Group(); T = collections.Counter(); bad = []
for f in sorted(glob.glob('/home/user/erdos811-workspace/prover/lanes/LQB/data/models/*.json')):
    J = json.load(open(f)); ws = J.get('words')
    if isinstance(ws, (list, tuple)) and len(ws) == 2 and isinstance(ws[1], list): ws = ws[1]
    if not ws or not isinstance(ws[0], str): T['skipped (format)'] += 1; continue
    words = [[int(c) for c in w] for w in ws]; prof = {tuple(w.count(c) for c in range(6)) for w in words}
    if len(prof) != 1: T['skipped (no common colour profile)'] += 1; continue
    kap = prof.pop()
    if len(set(kap)) > 1: K = max(kap); pad = [c for c in range(6) for _ in range(K - kap[c])]; words = [w + pad for w in words]
    N = len(words[0]); T['families'] += 1
    covering = all(any(w[x] == c for w in words) for x in range(N) for c in range(6)); T['covering'] += covering
    ns = [(sum(a == b for a, b in zip(p, q)), i, j) for (i, p), (j, q) in itertools.combinations(list(enumerate(words)), 2) if not is_sc(set(zip(p, q)))]
    if not ns: T['no non-sc pair'] += 1; continue
    T['with non-sc pairs'] += 1; t = min(ns)[0]
    for a, i, j in ns:
        if a != t: continue
        sup = set(zip(words[i], words[j])); S = sum(1 << (6 * x + y) for x, y in sup); T['min-agreement non-sc pairs'] += 1
        if not all((c, c) in sup for c in range(6)): T['  of which missing a diagonal cell (class (a))'] += 1; continue
        c = idx[symcanon.canon(G, S)]; s = int(st[c]); lab = {1: 'covered by a cube', 0: 'not processed', -1: 'FEASIBLE at depth 1', -2: 'UNKNOWN'}[1 if s > 0 else s]
        # depth-1 complete: every label (a,b,c) with (a,b) in S has a word of the family covering an (a,b)-row in colour c
        u, v = words[i], words[j]; rows = collections.defaultdict(list)
        for x in range(N): rows[(u[x], v[x])].append(x)
        complete = all(any(w[x] == c for w in words for x in rows[(a, b)]) for (a, b) in sup for c in range(6) if c not in (a, b))
        T['  class (b) pair of record: depth-1 complete=%s, class status: %s' % (complete, lab)] += 1
        if complete and s > 0: bad.append((os.path.basename(f), i, j, S))
for k, v in T.items(): print(k, v)
print('families that are depth-1 complete for a pair of record whose support lies in a learnt cube (must be empty):', bad)
