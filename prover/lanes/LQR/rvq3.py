# rvq3.py (L-QR round 3): verify (rverify.py) every certificate named in the scan log that has no verification record for its content yet.
#   python3 rvq3.py [budget_sec] [IDX,...]
import sys, json, os, subprocess, time
import rstat3, rcert
SCR = rstat3.SCR; LOG = SCR + 'rv.jsonl'; budget = float(sys.argv[1]) if len(sys.argv) > 1 else 1000; t0 = time.time()
only = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else None; have = set()
if os.path.exists(LOG):
    for l in open(LOG):
        r = json.loads(l); have.add((r['cert'], r['cert_md5']))
for r in rstat3.recs():
    c = r.get('cert')
    if not c or (only and r['idx'] not in only): continue
    if (rcert.name(c), rcert.md5(c)) in have: continue
    if time.time() - t0 > budget: sys.exit(3)
    subprocess.run(['nice', '-n', '10', 'python3', 'rverify.py', c if os.path.exists(c) else c + '.gz', SCR, '--log=' + LOG, '--timeout=900'], stdout=subprocess.DEVNULL)
    last = json.loads(open(LOG).read().strip().split('\n')[-1]); have.add((last['cert'], last['cert_md5'])); print(last['cert'], last['header'], last['result'], last['check'], flush=True)
