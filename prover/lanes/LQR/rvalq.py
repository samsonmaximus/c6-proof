# rvalq.py (L-QR): validation queue.  For every certified support: (a) rval.py (small N, hypothesis-satisfying D, must be UNSAT) on every
#   SAT-certified certificate with at most MAXN nodes; (b) rnearq.py (boundary test at N = 6*kmax) on the certificate with most stored cuts
#   among the 8-node ones.   python3 rvalq.py budget [a|b] [idx,...]
import sys, json, os, subprocess, time, hashlib
import rstatus, rreport
budget = float(sys.argv[1]); which = sys.argv[2] if len(sys.argv) > 2 else 'ab'; only = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else None
SCR = rstatus.SCR; t0 = time.time(); done = set()
if os.path.exists(SCR + 'rvalq.done'): done = set(open(SCR + 'rvalq.done').read().split())
def mark(k): open(SCR + 'rvalq.done', 'a').write(k + '\n'); done.add(k)
for i in sorted(rstatus.L):
    if only and i not in only: continue
    for scheme in ('diag', 'sum'):
        if not any(k[0] == i and k[1] == scheme for k in rstatus.R): continue
        ok, _ = rreport.section(i, scheme)
        if not ok: continue
        certs = []
        for P, n, st, runs in rstatus.status(i, scheme)[1]:
            rs = [r for r in rstatus.R[(i, scheme)].get(P, []) if r['result'] == 'INFEASIBLE']
            if rs:
                c = rs[0]['cert']; v = rreport.RV.get((os.path.basename(c), __import__('rcert').md5(c)))
                if v and v['result'] == 's UNSATISFIABLE': certs.append((v['stored_cuts'], v['nodes'], c))
        for cuts, nodes, c in certs:
            if 'a' in which and ('a:' + c) not in done and nodes <= 8:
                if time.time() - t0 > budget: sys.exit(3)
                r = subprocess.run(['nice', '-n', '10', 'python3', 'rval.py', c, '2', '60', '10'], capture_output=True, text=True); print(r.stdout.strip()[-300:], flush=True); mark('a:' + c)
        small = sorted([x for x in certs if x[1] <= 8], reverse=True)
        if 'b' in which and small and ('b:' + small[0][2]) not in done:
            if time.time() - t0 > budget: sys.exit(3)
            c = small[0][2]; r = subprocess.run(['nice', '-n', '10', 'python3', 'rnearq.py', c, '20', '150'], capture_output=True, text=True); print(r.stdout.strip()[:500], flush=True); mark('b:' + c)
        break
