# mk_p2_sample.py (L-QC): stratified sample of the depth-1 residue (classes FEASIBLE at depth 1) for the depth-2 designs.
#   python3 mk_p2_sample.py OUT.json PER_STRATUM TAG [TAG ...]       strata: shape x vertex cover number;  seed 811
import sys, json, random, collections, numpy as np
import lookup, vc
out, per, tags = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
M, idx, sh, fo = lookup.load(); st = lookup.merged_status(tags); V = vc.vc_all(M); names = ['6', '51', '42', '411', '222']
strata = collections.defaultdict(list)
for i in np.nonzero(st == -1)[0]: strata[(names[sh[i]], int(V[i]))].append(int(i))
rnd = random.Random(811); L = []
for k in sorted(strata):
    pick = rnd.sample(sorted(strata[k]), min(per, len(strata[k]))); print(k, 'population', len(strata[k]), 'sampled', len(pick))
    L += [dict(cls=i, mask=int(M[i]), shape=k[0], vc=k[1], forcing=bool(fo[i]), cells=bin(int(M[i])).count('1'), stratum=list(k)) for i in pick]
json.dump(L, open(out, 'w')); print('total', len(L))
