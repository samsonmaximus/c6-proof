# batch.py (L-QD): run designs on a list of supports with time caps (resumable).
#   python3 batch.py LIST(res54|classb) START COUNT 'DESIGN:cap DESIGN:cap' OUT.jsonl
import sys, json, time, os
import gen
which, start, count, designs, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), [d.split(':') for d in sys.argv[4].split()], sys.argv[5]
if which == 'res54': L = [dict(mask=r['mask'], cells=r['cells'], diag=r['diag']) for r in json.load(open('/home/user/erdos811-workspace/prover/lanes/LQH/residue_a.json'))]
else: L = json.load(open('classb_sample200.json'))
done = set()
if os.path.exists(out): done = {(r['idx'], r['design']) for r in map(json.loads, open(out))}
import random
order = list(range(len(L))); random.Random(5).shuffle(order); t00 = time.time(); budget = float(sys.argv[6]) if len(sys.argv) > 6 else 1e9
only = set(json.load(open(sys.argv[7]))) if len(sys.argv) > 7 else None
for i in order[start:start + count]:
    if time.time() - t00 > budget: break
    if only is not None and i not in only: continue
    S = gen.Sof(L[i]['mask'])
    for d, cap in designs:
        if (i, d) in done: continue
        try:
            rec, I = gen.run(S, d, float(cap), tag='%s_%d' % (which, i), export='certs/%s_%d_%s.json' % (which, i, d))
        except Exception as e:
            rec = dict(result='ERROR', err=repr(e)[:200], design=d)
        rec.update(idx=i, mask=L[i]['mask'], info={k: v for k, v in L[i].items() if k != 'mask'}); rec.pop('D', None)
        open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:300], flush=True)
        if rec['result'] == 'INFEASIBLE': break
