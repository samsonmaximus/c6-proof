# r45_count.py (REF_45): recount of the table kills as a set of classes of the non-forcing class (a) list.
# Input: LQH/supports.bin (the list), the kill tables, and REF_45/batches.jsonl (my re-verification records).
# A batch counts as REFEREED iff my CNF has the lane's md5, header = clause count, CaDiCaL UNSAT and drat-trim VERIFIED.
import json, itertools, collections, sys
import numpy as np
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
T = L.load_tables(LQH); sup = T['sup']; n = len(sup)
print('list entries', n)
# ---- my own classification of the list
canon = L.canon_arr(sup)
assert len(np.unique(canon)) == n, 'two list entries in one orbit'
print('orbits distinct:', len(np.unique(canon)) == n)
def ctype(p):
    seen = set(); out = []
    for i in range(6):
        if i in seen: continue
        l = 0; j = i
        while j not in seen: seen.add(j); j = p[j]; l += 1
        out.append(l)
    return tuple(sorted(out))
union = np.zeros(n, dtype=np.uint64); forcing = np.zeros(n, dtype=bool)
for p in L.ORD6:
    pm = np.uint64(sum(1 << (6 * a + p[a]) for a in range(6))); inside = (sup & pm) == pm
    union[inside] |= pm
    if ctype(p) in ((3, 3), (6,)): forcing |= inside
total = union == sup
sc = np.zeros(n, dtype=bool)
for m in L.SCM_INT: sc |= (sup & ~np.uint64(m)) == 0
diagmask = np.uint64(sum(1 << (7 * a) for a in range(6))); fulldiag = (sup & diagmask) == diagmask
print('total support:', int(total.sum()), ' forcing:', int(forcing.sum()), ' sc:', int(sc.sum()))
clsA = ~sc & ~fulldiag; clsB = ~sc & fulldiag
print('class (a) non-forcing list (non-sc, a diagonal cell missing):', int(clsA.sum()), ' class (b):', int(clsB.sum()))
assert total.all() and not forcing.any()
index_of = {int(c): i for i, c in enumerate(canon)}
# ---- the batches
recs = [json.loads(l) for l in open(HERE + '/batches.jsonl')]
recs = {r['line']: r for r in recs if r.get('complete')}
cache = {}
def table(kind, level, std):
    key = (kind, level, std)
    if key not in cache:
        idx = L.kills_of(T, kind, level, std); codes = (T['cell3'] if kind == 3 else T['row4'])[idx].astype(np.int64)
        ims = L.std_images(sup[idx], codes, kind); cache[key] = (idx, ims, L.canon_arr(ims))
    return cache[key]
killed = {}          # list index -> set of table names
per_table = collections.defaultdict(set); nb = collections.Counter(); notref = []
batch_rows = []
for ln in sorted(recs):
    r = recs[ln]
    ok = r['md5_equal'] and r['header_ok'] and r['result'] == 's UNSATISFIABLE' and r['check'] == 's VERIFIED'
    name = ('S1' if r['kind'] == 3 and r['level'] == 1 else 'M1' if r['kind'] == 3 else 'M2') + '_' + r['std']
    if not ok: notref.append(r['tag']); continue
    idx, ims, cims = table(r['kind'], r['level'], r['std']); s, k = r['start'], r['kills']
    stdbit = 1 if r['std'] == 'off' else 0
    for i, im, c in zip(idx[s:s + k], ims[s:s + k], cims[s:s + k]):
        j = index_of[int(c)]                    # the class of the image, found through MY canonical form
        assert j == int(i), 'image not in the orbit of its list entry'
        assert (int(im) >> stdbit) & 1
        killed.setdefault(j, set()).add(name); per_table[name].add(j)
    nb[name] += 1; batch_rows.append((ln, r['tag'], k))
print('refereed batches:', sum(nb.values()), dict(nb), ' not refereed:', notref)
K = np.zeros(n, dtype=bool); K[list(killed)] = True
print('classes killed by refereed batches:', int(K.sum()))
for name in sorted(per_table): print('   ', name, len(per_table[name]))
print('killed classes outside class (a) list:', int((K & ~clsA).sum()))
print('killed at two tables:', sum(1 for v in killed.values() if len(v) > 1))
rest = np.nonzero(clsA & ~K)[0]
print('class (a) entries not killed by a refereed batch:', len(rest))
res = json.load(open(LQH + '/residue_final.json')); rc = set(int(c) for c in L.canon_arr(np.array([r['mask'] for r in res], dtype=np.uint64)))
print('residue_final.json: entries', len(res), 'distinct classes', len(rc), ' equal to the not-killed set:', rc == set(int(canon[i]) for i in rest))
print('lane table: status_r3 == 5 equals the not-killed set:', set(np.nonzero(T['status4'] == 5)[0].tolist()) == set(rest.tolist()))
# lane status tables vs my set
st3 = T['status3']; st4 = T['status4']
print('lane status counts: S1', int((st3 == 1).sum()), 'M1', int((st3 == 2).sum()), 'M2', int((st4 == 4).sum()), 'left', int((st4 == 5).sum()),
      ' status -1 (not class a):', int((st3 == -1).sum()), ' equals ~clsA:', bool(((st3 == -1) == ~clsA).all()))
json.dump(dict(list_entries=n, classA=int(clsA.sum()), classB=int(clsB.sum()), sc=int(sc.sum()), refereed_batches=sum(nb.values()), by_table_batches=dict(nb),
               killed_classes=int(K.sum()), by_table={k: len(v) for k, v in per_table.items()}, not_killed=[int(i) for i in rest],
               not_killed_masks=[int(sup[i]) for i in rest], not_refereed=notref),
          open(HERE + '/count.json', 'w'), indent=1)
np.save(HERE + '/killed_refereed.npy', K)
