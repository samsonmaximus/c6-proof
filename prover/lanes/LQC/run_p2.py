# run_p2.py (L-QC): depth-2 designs of DPROOF 6.4 (engine of lane L-QD, read only) on a sample of the depth-1 residue.
#   python3 run_p2.py LIST.json OUT.jsonl CAP_RG CAP_L2g [DESIGNS, default RG,L2g]
# For each support: design RG (L1 + join nodes for two words chosen on ONE diagonal row); if not refuted, design L2g (L1 + conditional
# words covering a row of (u,v,p)-type (g,g,g) under every diagonal coverage word p).  Caps are wall-clock seconds of the L-QD engine.
# A refuted instance is exported as a certificate for LQD/dqverify.py (scratch directory).
import sys, json, os
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD'); import gen
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/p2certs/'; os.makedirs(SC, exist_ok=True)
L = json.load(open(sys.argv[1])); out = sys.argv[2]; caps = dict(RG=float(sys.argv[3]), L2g=float(sys.argv[4])); designs = sys.argv[5].split(',') if len(sys.argv) > 5 else ['RG', 'L2g']
done = {(r['cls'], r['design']) for r in map(json.loads, open(out))} if os.path.exists(out) else set()
for e in L:
    S = gen.Sof(e['mask'])
    for d in designs:
        if (e['cls'], d) in done: continue
        try: rec, I = gen.run(S, d, caps[d], tag='c%d' % e['cls'], export=SC + 'c%d_%s.json' % (e['cls'], d))
        except Exception as ex: rec = dict(result='ERROR', err=repr(ex)[:200], design=d)
        rec.update(cls=e['cls'], mask=e['mask'], shape=e['shape'], vc=e['vc'], forcing=e['forcing']); rec.pop('D', None)
        open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:260], flush=True)
        if rec['result'] == 'INFEASIBLE': break
