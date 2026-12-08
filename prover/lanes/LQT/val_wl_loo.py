#!/usr/bin/env python3
"""val_wl_loo.py (L-QT, round 2): leave-one-out control for the word-level cross-check (val_wl.py).  For a plain depth-2 certificate and one D:
 for every conditional node n, the instance WITHOUT n is solved at word level (L-QD's wl.py).  If some of these are SAT, the UNSAT answer for the
 full instance is not an artefact of the encoding, and the nodes whose removal gives SAT are needed at this D.
   python3 val_wl_loo.py cert.json TMO 'D'"""
import sys, json, gzip
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD')
import wl
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt'
f = sys.argv[1]; tmo = int(sys.argv[2]); J = json.loads(gzip.open(f, 'rb').read() if f.endswith('.gz') else open(f, 'rb').read())
D = [[int(x) for x in r.split(',')] for r in sys.argv[3].split('/')]; out = []
for n in J['nodes'][2:]:
    J1 = dict(J, nodes=[m for m in J['nodes'] if m['id'] != n['id']]); res, words, info = wl.solve(J1, D, tmo, tag='lqt_loo', scr=SCR); out.append((n['req'], res, info['sec'])); print(n['req'], res, info['sec'], flush=True)
r = dict(cert=f, D=sys.argv[3], N=6 * sum(D[0]), leave_one_out=out, n_sat=sum(1 for x in out if x[1] == 'SAT'), n_unsat=sum(1 for x in out if x[1] == 'UNSAT')); open('val_wl.jsonl', 'a').write(json.dumps(r) + '\n')
