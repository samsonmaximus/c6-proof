# rvq.py (L-QR): verify (rverify.py) every certificate of the supports whose regions are all infeasible, if not verified yet.
#   python3 rvq.py [budget_sec] [idx,...]
import sys, json, os, subprocess, time, hashlib
import rstatus
SCR = rstatus.SCR; LOG = SCR + 'rv.jsonl'; budget = float(sys.argv[1]) if len(sys.argv) > 1 else 1000; t0 = time.time()
only = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else None
have = {}
if os.path.exists(LOG):
    for l in open(LOG):
        r = json.loads(l); have[(r['cert'], r['cert_md5'])] = r
for i in sorted(rstatus.L):
    if only and i not in only: continue
    for scheme in ('sum', 'diag'):
        allk, rows = rstatus.status(i, scheme)
        if not allk and 'force' not in sys.argv: continue
        for P, n, st, runs in rows:
            for r in rstatus.R.get((i, scheme), {}).get(P, []) + (rstatus.split_halves(i, scheme, P) or []):
                if r['result'] != 'INFEASIBLE': continue
                c = r['cert']; md5 = __import__('rcert').md5(c)
                if (os.path.basename(c), md5) in have: continue
                if time.time() - t0 > budget: sys.exit(3)
                subprocess.run(['nice', '-n', '10', 'python3', 'rverify.py', c if os.path.exists(c) else c + '.gz', SCR, '--log=' + LOG, '--timeout=900'], stdout=subprocess.DEVNULL)
                last = json.loads(open(LOG).read().strip().split('\n')[-1]); print(last['cert'], last['header'], last['result'], last['check'], flush=True)
