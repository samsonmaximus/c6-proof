#!/usr/bin/env python3
"""laud_cover_table.py (L-AUD): per-class cover table from the pairs written by laud_cover.   python3 laud_cover_table.py WORKDIR CLASSES.bin
Per class and per cube status (R34, R38, CERT = certified without referee record, NONE = no certified batch): number of covering
cubes and the first covering cube.  Writes WORKDIR/cover_table.npz and prints the counts."""
import sys, json, numpy as np, collections
work, clsfile = sys.argv[1], sys.argv[2]
A = np.fromfile(clsfile, dtype=np.uint64); n = len(A)
T = json.load(open(work + '/cube_table.json')); cubes = T['cubes']; ST = ['R34', 'R38', 'CERT', 'NONE']
cst = np.array([ST.index(c['status']) for c in cubes], dtype=np.int8)
P = np.fromfile(work + '/pairs.bin', dtype=np.uint32).reshape(-1, 2); cl = P[:, 0].astype(np.int64); g = P[:, 1].astype(np.int64)
cnt = np.zeros((4, n), dtype=np.int32); first = np.full((4, n), -1, dtype=np.int32)
for s in range(4):
    sel = cst[g] == s; c = cl[sel]; gg = g[sel]
    cnt[s] = np.bincount(c, minlength=n)
    f = np.full(n, 1 << 30, dtype=np.int64); np.minimum.at(f, c, gg); first[s] = np.where(f < (1 << 30), f, -1)
# depth of the design of the covering cubes
d2 = np.array([c['design'] in ('RG', 'RGL', 'S') for c in cubes]); certd = cst <= 2
cnt_d1 = np.bincount(cl[certd[g] & ~d2[g]], minlength=n); cnt_d2 = np.bincount(cl[certd[g] & d2[g]], minlength=n)
np.savez_compressed(work + '/cover_table.npz', cnt=cnt, first=first, cnt_d1=cnt_d1, cnt_d2=cnt_d2)
ref = (cnt[0] + cnt[1]) > 0; cert = ref | (cnt[2] > 0); anyc = cert | (cnt[3] > 0)
res = collections.OrderedDict()
res['classes'] = n; res['pairs'] = int(len(P))
res['covered_by_R34_cube'] = int((cnt[0] > 0).sum()); res['covered_by_R38_cube'] = int((cnt[1] > 0).sum())
res['covered_by_refereed_cube'] = int(ref.sum())
res['covered_by_certified_cube'] = int(cert.sum())
res['covered_only_by_unrefereed_certified'] = int((cert & ~ref).sum())
res['covered_only_by_uncertified'] = int((anyc & ~cert).sum())
res['covered_by_none'] = int((~anyc).sum())
res['not_covered_by_certified'] = int((~cert).sum())
res['covered_by_certified_depth1'] = int((cnt_d1 > 0).sum()); res['covered_by_certified_depth2'] = int((cnt_d2 > 0).sum())
res['covered_by_certified_depth2_only'] = int(((cnt_d2 > 0) & (cnt_d1 == 0)).sum())
sh = ((A >> np.uint64(40)) & np.uint64(15)).astype(int); fo = ((A >> np.uint64(44)) & np.uint64(1)).astype(int); names = ['6', '51', '42', '411', '222']
res['by_shape_forcing'] = {'%s/%d' % (names[s], f): dict(classes=int(((sh == s) & (fo == f)).sum()), refereed=int((ref & (sh == s) & (fo == f)).sum()), certified=int((cert & (sh == s) & (fo == f)).sum()))
                           for s in range(5) for f in (0, 1) if ((sh == s) & (fo == f)).any()}
json.dump(res, open(work + '/cover_counts.json', 'w'), indent=1)
print(json.dumps(res, indent=1))
