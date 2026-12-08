# val_wrong_find.py: search real covering RF (split) families for a counterexample to the "rule" with the wrong weights (0.45, 0.39, 0.45)
import random, json, collections, numpy as np, val_sem
al = (0.45, 0.39, 0.45); rnd = random.Random(3); found = []; trials = 0; hist = collections.Counter()
F = val_sem.Fam(val_sem.split_family(12, rnd))
fams = [('full split family N=12', F)] + [('covering split subfamily N=18, %d words' % m, val_sem.Fam(val_sem.split_family(18, rnd, m))) for m in (60, 200)]
for tag, F in fams:
    for _ in range(4000):
        Ts = [np.array(sorted(rnd.sample(range(F.N), rnd.choice((3, 4, 5, 6))))) for _ in range(3)]; arr = rnd.choice(val_sem.ARR); ms = F.mins(Ts, arr); trials += 1
        if ms is None: continue
        mx = [float(m.max()) for m in ms]; s = sum(float(m.mean()) for m in ms); assert s >= 1 - 1e-9
        if all(mx[i] < al[i] for i in range(3)):
            hist[tag] += 1
            if len(found) < 2: found.append(dict(family=tag, classes=[t.tolist() for t in Ts], colours=list(arr), max_m=[round(x, 4) for x in mx], avg_sum=round(s, 4)))
print(json.dumps(dict(weights=al, trials=trials, counterexamples=dict(hist), examples=found), indent=1))
