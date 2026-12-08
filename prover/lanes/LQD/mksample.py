# mksample.py (L-QD): stratified sample of 200 class-(b) supports (full diagonal, non-sc) from L-QH's non-forcing list
# (LQH/supports.bin, read only).  Strata = L-QB's shape table: component sizes of the off-diagonal graph x (b1 = off-diagonal
# part anti-sc / b2 = not).  Seed 811.
import numpy as np, itertools, collections, json, random
A = np.fromfile('/home/user/erdos811-workspace/prover/lanes/LQH/supports.bin', dtype=np.uint64)
B10 = [B for B in itertools.combinations(range(6), 3) if 0 in B]
def cells(m): return {(a, b) for a in range(6) for b in range(6) if (int(m) >> (6 * a + b)) & 1}
def sc(S): return any(all((a in B) == (b in B) for a, b in S) or all((a in B) != (b in B) for a, b in S) for B in B10)
def comps(E):
    par = list(range(6))
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for a, b in E: par[f(a)] = f(b)
    return tuple(sorted(collections.Counter(f(x) for x in range(6)).values(), reverse=True))
strata = collections.defaultdict(list)
for m in A:
    S = cells(m)
    if not all((a, a) in S for a in range(6)) or sc(S): continue
    off = {(a, b) for a, b in S if a != b}
    strata[(''.join(map(str, comps(off))), 'b1' if sc(off) else 'b2')].append(int(m))
quota = {('6', 'b1'): 20, ('6', 'b2'): 80, ('51', 'b1'): 15, ('51', 'b2'): 40, ('42', 'b1'): 7, ('42', 'b2'): 13, ('411', 'b1'): 8, ('411', 'b2'): 16, ('222', 'b1'): 1}
rnd = random.Random(811); out = []
for k in sorted(strata):
    L = sorted(strata[k]); q = min(quota.get(k, 0), len(L)); pick = rnd.sample(L, q)
    print(k, 'population', len(L), 'sampled', q)
    out += [dict(mask=m, comps=k[0], cls=k[1], cells=bin(m).count('1')) for m in pick]
json.dump(out, open('classb_sample200.json', 'w')); print('total', len(out))
