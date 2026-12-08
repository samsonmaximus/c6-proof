#!/usr/bin/env python3
"""laud_cover_xcheck.py (L-AUD): second cover method on a sample of cubes, from the other side of the definition.
   python3 laud_cover_xcheck.py WORKDIR CLASSES.bin OUT.json [NRANDOM]
For each sampled cube: the set of classes with SOME MEMBER matching the cube (all 1440 images of every canonical support are
computed and tested against the cube itself), compared with the set written by laud_cover (images of the cube tested against
the canonical support).  numpy only; no code shared with laud_cover.c."""
import sys, json, itertools, random, numpy as np
work, clsfile, outp = sys.argv[1], sys.argv[2], sys.argv[3]; NR = int(sys.argv[4]) if len(sys.argv) > 4 else 40
A = np.fromfile(clsfile, dtype=np.uint64); M = A & np.uint64((1 << 36) - 1); n = len(M)
cubes = json.load(open(work + '/cube_table.json'))['cubes']
P = np.fromfile(work + '/pairs.bin', dtype=np.uint32).reshape(-1, 2)
random.seed(811); pick = set(random.sample(range(len(cubes)), NR))
for c in cubes:
    if c['tag'] in ('unk2', 'rg3') or (c['tag'] == 's8' and c['cube'] >= 110) or (c['tag'] == 'ab20' and c['cube'] in (2140, 2686)) or (c['tag'] == 'rgl'): pick.add(c['gid'])
pick = sorted(pick); pos = np.array([cubes[g]['pos'] for g in pick], dtype=np.uint64); neg = np.array([cubes[g]['neg'] for g in pick], dtype=np.uint64)
cov = np.zeros((len(pick), n), dtype=bool)
rowsv = [((M >> np.uint64(6 * a)) & np.uint64(63)).astype(np.int64) for a in range(6)]
for p in itertools.permutations(range(6)):
    for tr in (0, 1):
        img = np.zeros(n, dtype=np.uint64)
        for a in range(6):
            tab = np.zeros(64, dtype=np.uint64)
            for v in range(64):
                o = 0
                for b in range(6):
                    if v >> b & 1: o |= 1 << (6 * p[b] + p[a] if tr else 6 * p[a] + p[b])
                tab[v] = o
            img |= tab[rowsv[a]]
        for k in range(len(pick)):
            cov[k] |= ((img & pos[k]) == pos[k]) & ((img & neg[k]) == np.uint64(0))
res = []; bad = 0
order = np.argsort(P[:, 1], kind='stable'); Ps = P[order]; starts = np.searchsorted(Ps[:, 1], pick, 'left'); ends = np.searchsorted(Ps[:, 1], pick, 'right')
for k, g in enumerate(pick):
    mine = np.zeros(n, dtype=bool); mine[Ps[starts[k]:ends[k], 0]] = True
    eq = bool((mine == cov[k]).all()); bad += not eq
    res.append(dict(gid=g, tag=cubes[g]['tag'], cube=cubes[g]['cube'], classes=int(cov[k].sum()), equal=eq))
json.dump(dict(cubes_checked=len(pick), unequal=bad, rows=res), open(outp, 'w'))
print('cubes checked', len(pick), 'unequal', bad, 'classes matched in all', int(sum(r['classes'] for r in res)))
