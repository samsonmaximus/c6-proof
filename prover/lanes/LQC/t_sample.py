# t_sample.py (L-QC): universal engine on L-QD's class (b) sample (validation (i)) with cube sizes and coverage counts.
#   python3 t_sample.py OUT.jsonl CAP idx idx ... | all
import sys, json, time, numpy as np
import cq
L = json.load(open('../LQD/classb_sample200.json')); R = json.load(open('../LQD/classb_sample200_results.json'))
A = np.fromfile('classb_all.bin', dtype=np.uint64); M = A & np.uint64((1 << 36) - 1)
out = sys.argv[1]; cap = float(sys.argv[2]); ids = list(range(200)) if sys.argv[3] == 'all' else [int(x) for x in sys.argv[3:]]
import os as _os
if _os.path.exists(out): ids = [i for i in ids if i not in {json.loads(l)['idx'] for l in open(out)}]
import os
E = cq.Engine(fine=os.environ.get('FINE', '1') == '1', boost=float(os.environ.get('BOOST', '0'))); G = E.G
def covered(pos, neg):
    seen = set(); cov = np.zeros(len(M), dtype=bool)
    for g in range(1440):
        p, n = G.img_mask(g, pos), G.img_mask(g, neg)
        if (p, n) in seen: continue
        seen.add((p, n)); cov |= ((M & np.uint64(p)) == np.uint64(p)) & ((M & np.uint64(n)) == 0)
    return cov
for i in ids:
    S = L[i]['mask']; t0 = time.time(); v, inf = E.kill(S, cap)
    rec = dict(idx=i, mask=S, cells=L[i]['cells'], comps=L[i]['comps'], lqd=R[str(i)]['result'], lqd_sec=R[str(i)]['sec'], verdict=v, it=inf['it'], newcuts=inf['newcuts'], newclauses=inf['newclauses'], sec=inf['sec'], pool=len(E.recs) - E.nstatic, clauses=len(E.log), stat=dict(E.stat), nlp=E.nlp)
    if v == 'KILLED':
        t1 = time.time(); pos, neg = E.shrink_core(inf['core'], inf['labels']); rec.update(pos=pos, neg=neg, lits=bin((pos | neg) & ~cq.DIAG).count('1'), rawcore=len(inf['core']), shrink_sec=round(time.time() - t1, 2))
        rec['classes_covered'] = int(covered(pos, neg).sum())
    if v == 'UNKNOWN' and 'fail' in inf: rec['fail'] = inf['fail']
    open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
