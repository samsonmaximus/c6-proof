# run_dq_sample.py (L-QC): design L1 of the EXISTING engine (LQD/dq.py through LQD/gen.py, read only) on a list of supports.
#   python3 run_dq_sample.py LIST.json OUT.jsonl CAP START STEP [DESIGN]
import sys, json, time, os
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD'); import gen
L = json.load(open(sys.argv[1])); out = sys.argv[2]; cap = float(sys.argv[3]); start = int(sys.argv[4]); step = int(sys.argv[5]); design = sys.argv[6] if len(sys.argv) > 6 else 'L1'
done = {(r['idx'], r['design']) for r in map(json.loads, open(out))} if os.path.exists(out) else set()
for i in range(start, len(L), step):
    if (i, design) in done: continue
    S = gen.Sof(L[i]['mask'])
    try: rec, I = gen.run(S, design, cap, tag='%s_%d' % (os.path.basename(sys.argv[1]), i))
    except Exception as e: rec = dict(result='ERROR', err=repr(e)[:200], design=design)
    rec.update(idx=i, mask=L[i]['mask'], stratum=L[i].get('stratum')); rec.pop('D', None)
    open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:240], flush=True)
