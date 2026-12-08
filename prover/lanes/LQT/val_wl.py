#!/usr/bin/env python3
"""val_wl.py (L-QT, round 2): WORD-LEVEL cross-check of a plain tree certificate at explicit small N (Evidence), using L-QD's independent
encoder wl.py (imported read-only; it shares no code with the engine).
   python3 val_wl.py cert.json TMO 'D' ['D' ...]         D = 6 rows of 6 integers, rows separated by '/', entries by ','
 For each D (which must satisfy the hypotheses of the certificate):  the configuration of the certificate is searched for at N = 6k words
 level: expected UNSAT.   Control: the same with the level-1 word only (expected SAT when the depth-1 instance is realisable)."""
import sys, json, gzip
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD')
import wl
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt'
f = sys.argv[1]; tmo = int(sys.argv[2]); J = json.loads(gzip.open(f, 'rb').read() if f.endswith('.gz') else open(f, 'rb').read())
hy = [({tuple(k): x for k, x in co}, ka) for co, ka in J['hyps']]
for ds in sys.argv[3:]:
    D = [[int(x) for x in r.split(',')] for r in ds.split('/')]; k = sum(D[0])
    inreg = all(sum(x * D[a][b] for (a, b), x in co.items()) >= ka * k for co, ka in hy)
    res, words, info = wl.solve(J, D, tmo, tag='lqt_wl', scr=SCR)
    J1 = dict(J, nodes=J['nodes'][:2]); res1, w1, info1 = wl.solve(J1, D, tmo, tag='lqt_wl1', scr=SCR)
    r = dict(cert=f, D=ds, N=6 * k, D_in_region=inreg, full_instance=res, control_level1_only=res1, vars=info['vars'], clauses=info['clauses'], sec=info['sec']); print(json.dumps(r), flush=True); open('val_wl.jsonl', 'a').write(json.dumps(r) + '\n')
