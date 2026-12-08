#!/usr/bin/env python3
"""twohub.py (L-QC, round 2, Task 3): the two-hub family (vertex cover number 2 of the off-diagonal graph) at depth 2.

  python3 twohub.py RESULTS.jsonl [RESULTS2.jsonl ...]  > table (stdout);  writes twohub_resist.json

Input: record files of cover.py (one line per processed class; the LAST record of a class counts; later files override earlier
ones) together with the status arrays state_TAG/status.npy of the same runs (TAG read from the file name results_cover_TAG.jsonl),
so that classes killed by a cube learnt on ANOTHER class are counted as killed.
For every two-hub class of residue_depth1_feasible.json the verdict of the deepest run is reported, and for the classes that are
not killed the feasible pair matrix D of the LP (line sums 1, total mass 6):
  diag      = sum of D(a,a)                      (6 * agr(u,v) / N)
  hubmass   = mass of the off-diagonal cells (all of them lie in the two hub rows and hub columns)
  hh        = mass of the two cells joining the hubs
  top       = the three heaviest off-diagonal cells
  dsc       = min over the 20 split-compatible masks of the mass OUTSIDE the mask (0 iff D is split-compatible)
  dsc_cells = the cells outside the best mask that carry mass
"""
import sys, json, os, itertools, collections
import numpy as np
import hubs

MASKS = []
for B in itertools.combinations(range(6), 3):
    if 0 not in B: continue
    MASKS.append((B, 'same', {(a, b) for a in range(6) for b in range(6) if (a in B) == (b in B)}))
    MASKS.append((B, 'cross', {(a, b) for a in range(6) for b in range(6) if (a in B) != (b in B)}))

def analyse(mask, D):
    D = {(int(k) // 6, int(k) % 6): float(v) for k, v in D.items()}
    off = {s: v for s, v in D.items() if s[0] != s[1]}
    H = next(H for H in itertools.combinations(range(6), 2) if all(a in H or b in H for a, b in off))
    best = min(((sum(v for s, v in D.items() if s not in M), B, kind) for B, kind, M in MASKS), key=lambda x: x[0])
    Mb = next(M for B, kind, M in MASKS if (B, kind) == (best[1], best[2]))
    return dict(hubs=list(H), diag=round(sum(v for s, v in D.items() if s[0] == s[1]), 4), hubmass=round(sum(off.values()), 4),
                hh=round(D.get(H, 0) + D.get(H[::-1], 0), 4), top=[['%d%d' % s, round(v, 4)] for s, v in sorted(off.items(), key=lambda x: -x[1])[:3]],
                dsc=round(best[0], 4), dsc_mask=[list(best[1]), best[2]], dsc_cells=[['%d%d' % s, round(v, 4)] for s, v in sorted(D.items()) if s not in Mb and v > 1e-9],
                zero_cells=['%d%d' % s for s, v in sorted(D.items()) if v < 1e-9])

if __name__ == '__main__':
    R = [e for e in json.load(open('residue_depth1_feasible.json')) if e['vc'] == 2]; ids = {e['cls'] for e in R}
    last = {}; killed = {}
    for f in sys.argv[1:]:
        tag = os.path.basename(f)[len('results_cover_'):-len('.jsonl')]
        for l in open(f):
            r = json.loads(l)
            if r['cls'] in ids: r['run'] = tag; last[r['cls']] = r
        st = np.load('state_%s/status.npy' % tag)
        for c in ids:
            if st[c] > 0: killed[c] = tag
    out = []; tab = collections.Counter()
    for e in R:
        c = e['cls']; r = last.get(c); prof = hubs.hub_profile(e['mask'])
        v = 'KILLED' if c in killed else (r['verdict'] if r else 'not processed'); row = dict(cls=c, mask=e['mask'], shape=e['shape'], cells=e['cells'], verdict=v, run=killed.get(c) or (r['run'] if r else None), hub_arcs=prof[0], leaves=list(prof[1]))
        tab[(e['shape'], v)] += 1
        if v == 'FEASIBLE' and 'D' in r: row.update(analyse(e['mask'], r['D']))
        out.append(row)
    json.dump([r for r in out if r['verdict'] != 'KILLED'], open('twohub_resist.json', 'w'), indent=0)
    print('two-hub classes in the depth-1 residue:', len(R)); print('shape verdict count')
    for k, n in sorted(tab.items()): print(' ', k[0], k[1], n)
    F = [r for r in out if r['verdict'] == 'FEASIBLE' and 'dsc' in r]
    if F:
        print('FEASIBLE classes with a feasible D: %d;  diag mass min/median/max %.3f %.3f %.3f;  distance to sc (mass outside the best mask) min/median/max %.3f %.3f %.3f' % (
            len(F), min(r['diag'] for r in F), float(np.median([r['diag'] for r in F])), max(r['diag'] for r in F), min(r['dsc'] for r in F), float(np.median([r['dsc'] for r in F])), max(r['dsc'] for r in F)))
        print('cls shape cells hubs hub-arcs diag hubmass hh dsc mask | cells outside the mask | top cells')
        for r in F: print(' ', r['cls'], r['shape'], r['cells'], r['hubs'], r['hub_arcs'], r['diag'], r['hubmass'], r['hh'], r['dsc'], r['dsc_mask'], '|', r['dsc_cells'], '|', r['top'])
