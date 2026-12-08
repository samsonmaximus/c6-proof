#!/usr/bin/env python3
"""fam_test.py: sanity tests of fam.py at N = 30 (lambda = 5, centre 1, leaves 1,1,1,1) and on a split family (positive control)."""
import json, sys, fam, fam_bf
D = fam.star(1, [1, 1, 1, 1])
# 1. requirement mode, variant F: one word covering the centre row in colour 1  (expected SAT) ; decoded words brute-force checked
for reqs, var in (([((0, 0), 1)], 'F'), ([((0, 0), 1)], 'R'), ([((0, 0), c) for c in range(1, 6)], 'F'), ([((0, 0), c) for c in range(1, 6)], 'R')):
    r = fam.run(D, len(reqs), var, 'req', reqs, tmo=120)
    chk = fam_bf.full_check(r['words'], D, var, reqs, 'req') if 'words' in r else None
    print(json.dumps(dict(reqs=r['reqs'], variant=var, result=r['result'], vars=r['vars'], clauses=r['clauses'], build=r['build_sec'], solve=r['solve_sec'], bf=chk)), flush=True)
# 2. positive control: a table that is split-compatible (the identity pair u = v is not allowed as "D"; use the transposition table (0 1) on 1 row):
#    D = diag except D(0,1) = D(1,0) = 1  -- support inside the mask {0,1,2}: full covering families exist (split families).  Expected SAT for m large enough.
Dt = [[0] * 6 for _ in range(6)]
for g in range(6): Dt[g][g] = 2
Dt[0][0] = Dt[1][1] = 1; Dt[0][1] = Dt[1][0] = 1
for m in (4, 6, 8):
    r = fam.run(Dt, m, 'F', 'full', tmo=120)
    chk = fam_bf.full_check(r['words'], Dt, 'F') if 'words' in r else None
    print(json.dumps(dict(control='transposition table, N = 12, full covering', m=m, result=r['result'], vars=r['vars'], clauses=r['clauses'], solve=r['solve_sec'], bf=chk)), flush=True)
    if r['result'] == 'SAT': break
