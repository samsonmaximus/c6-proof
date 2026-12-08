#!/usr/bin/env python3
"""combined.py (L-QC, round 2): classes killed by a certified cube of ANY depth (depth 1 runs of final_tags.txt, and the depth-2
runs rgtest, rg, rgl, s, s6), recounted by covercheck; cross-table with the depth-1 status of final_count.py (final_status.npy).
Writes covered_any_depth.bin and residue_open_after_depth2.bin."""
import json, subprocess, collections, numpy as np, os
import lookup
M, idx, sh, fo = lookup.load(); cert = collections.defaultdict(list)
for l in open('results_cert.jsonl'):
    r = json.loads(l)
    if r.get('certified'): cert[r['tag']].append((r['first_cube'], r['last_cube']))
d2 = ['rgtest', 'rg', 'rgl', 's', 's6', 's7', 's8', 'rg3']; n = 0
with open('cubes_d2_certified.txt', 'w') as f:
    for t in d2:
        if not os.path.exists('cubes_%s.jsonl' % t): continue
        for l in open('cubes_%s.jsonl' % t):
            c = json.loads(l)
            if any(a <= c['cube'] <= b for a, b in cert[t]): f.write('%d %d\n' % (c['pos'], c['neg'])); n += 1
subprocess.run(['./covercheck', 'classb_all.bin', 'cubes_d2_certified.txt', 'covered_d2_certified.bin'], capture_output=True, text=True)
c2 = np.fromfile('covered_d2_certified.bin', dtype=np.uint8).astype(bool); st = np.load('final_status.npy')
print('certified depth-2 cubes:', n, '; classes matched by them:', int(c2.sum()))
names = {1: 'Certified killed at depth 1', -1: 'FEASIBLE at depth 1', -2: 'UNKNOWN at depth 1', 0: 'not processed at depth 1'}
for k in (1, -1, -2, 0): print('  %-28s %7d   of these inside a certified depth-2 cube: %6d' % (names[k], int((st == k).sum()), int(((st == k) & c2).sum())))
anyd = (st == 1) | c2; print('Certified killed at depth 1 or depth 2:', int(anyd.sum()), 'of', len(M), '; FEASIBLE at depth 1 and not killed at depth 2:', int(((st == -1) & ~c2).sum()),
                             '; UNKNOWN at depth 1, not killed:', int(((st == -2) & ~c2).sum()), '; not processed at any depth:', int(((st == 0) & ~c2).sum()))
anyd.astype(np.uint8).tofile('covered_any_depth.bin'); M[(st == 0) & ~c2].tofile('residue_open_after_depth2.bin')
