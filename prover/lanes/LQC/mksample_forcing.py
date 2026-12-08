# mksample_forcing.py (L-QC): stratified sample of FORCING class (b) supports from the exact census (classb_all.bin).
# All forcing class (b) supports have a strongly connected off-diagonal digraph (shape {6}).  Strata: number of cells
# (bucketed) x (b1 = off-diagonal part inside an anti-block mask B x B^c + B^c x B / b2 = not).  Seed 811.
import numpy as np, itertools, json, random, collections
A = np.fromfile('classb_all.bin', dtype=np.uint64); M = A & np.uint64((1 << 36) - 1); f = ((A >> np.uint64(44)) & np.uint64(1)).astype(bool)
F = [int(x) for x in M[f]]
B10 = [B for B in itertools.combinations(range(6), 3) if 0 in B]
anti = [sum(1 << (6 * a + b) for a in range(6) for b in range(6) if (a in B) != (b in B)) for B in B10]
diag = sum(1 << (7 * a) for a in range(6))
def bucket(n): return '<=16' if n <= 16 else '17-18' if n <= 18 else str(n) if n <= 23 else '24-25' if n <= 25 else '>=26'
strata = collections.defaultdict(list)
for m in F:
    off = m & ~diag; b1 = any(off & ~a == 0 for a in anti)
    strata[(bucket(bin(m).count('1')), 'b1' if b1 else 'b2')].append(m)
rnd = random.Random(811); out = []; tot = len(F)
for k in sorted(strata):
    L = sorted(strata[k]); q = min(len(L), max(8, round(240 * len(L) / tot))); pick = rnd.sample(L, q)
    print(k, 'population', len(L), 'sampled', q)
    out += [dict(mask=m, cells=bin(m).count('1'), stratum=list(k), population=len(L), sampled=q) for m in pick]
json.dump(out, open('forcing_sample.json', 'w')); print('total', len(out), 'of', tot)
