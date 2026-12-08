# rsumq.py (L-QR): queue for the two-smallest-sums scheme.  Resumable; stops after BUDGET seconds.
#   python3 rsumq.py idx,idx,... cap OUT.jsonl [budget=1100] [l2=hand]
import sys, json, os, time
import rlist, rtree, rsum
ids = [int(x) for x in sys.argv[1].split(',')]; cap = float(sys.argv[2]); out = sys.argv[3]; budget = 1100; l2 = 'hand'; scheme = 'sum'
for a in sys.argv[4:]:
    if a.startswith('budget='): budget = float(a[7:])
    if a.startswith('l2='): l2 = a[3:]
    if a.startswith('scheme='): scheme = a[7:]
L = rlist.load('all'); t00 = time.time()
done = {}
if os.path.exists(out):
    for r in map(json.loads, open(out)): done[(r['idx'], r['d'], r['c2'], r['l2mode'])] = r['result'] if r.get('scheme', 'sum') == scheme else done.get((r['idx'], r['d'], r['c2'], r['l2mode']))
for i in ids:
    S = L[i]['S']; m = L[i]['miss'][0] if len(L[i]['miss']) == 1 else None; assert scheme == 'diag' or m is not None
    for P, orb in rsum.pair_orbits(S, m, scheme):
        if any(done.get((i, d, c2, l2)) in ('INFEASIBLE', 'EMPTY-REGION') for d, c2 in (P, P[::-1])): continue
        for d, c2 in (P, P[::-1]):
            if done.get((i, d, c2, l2)) is not None: continue
            if time.time() - t00 + cap > budget: sys.exit(3)
            tag = 'r%d_%s_%d%d_%s' % (i, scheme, d, c2, l2)
            try: cell, c, L2, hyps = rsum.instance(S, m, d, c2, l2, scheme)
            except ValueError as ex: rec = dict(tag=tag, result='EMPTY-REGION', why=str(ex))
            else:
                rec, I = rtree.run(S, cell, c, L2, hyps, cap, tag, export='certs/%s.json' % tag); rec.pop('l2')
            rec.update(idx=i, d=d, c2=c2, l2mode=l2, scheme=scheme, orbit=orb, cap=cap); open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:300], flush=True)
            done[(i, d, c2, l2)] = rec['result']
            if rec['result'] in ('INFEASIBLE', 'EMPTY-REGION'): break
sys.exit(0)
