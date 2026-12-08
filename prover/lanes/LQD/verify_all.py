# verify_all.py (L-QD): run the independent verifier on every certificate in certs/ that has no record yet.
#   python3 verify_all.py BUDGET_SEC [per-cert timeout] [name filter]
import sys, os, json, glob, subprocess, time
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd'
budget = float(sys.argv[1]); tmo = int(sys.argv[2]) if len(sys.argv) > 2 else 300; flt = sys.argv[3] if len(sys.argv) > 3 else ''
done = {json.loads(l)['cert'] for l in open('results_dq.jsonl')} if os.path.exists('results_dq.jsonl') else set()
t0 = time.time()
for f in sorted(glob.glob('certs/*.json'), key=os.path.getsize):
    if os.path.basename(f) in done or flt not in f: continue
    if time.time() - t0 > budget: break
    try: subprocess.run(['python3', 'dqverify.py', f, SCR, '--timeout=%d' % tmo], timeout=3 * tmo + 120)
    except subprocess.TimeoutExpired: print('TIMEOUT', f, flush=True)
