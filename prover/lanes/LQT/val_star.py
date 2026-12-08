#!/usr/bin/env python3
"""val_star.py (L-QT, round 4): WORD-LEVEL cross-check of the two star certificates (TPROOF section 11) at explicit small N and tables (Evidence).
 Encoder: L-QD's wl.py (node-wise rainbow-freeness and rule of record, as in the engine; no code of the engine), plus unit clauses for the mixed row:
   certificate with mixed row "-sum mu(tau) >= 0" on node 1  <=>  the word of node 1 never has a forbidden (u,v,w)-type.
 For each table (c; n1..n4):   full  = the certificate's instance (expected UNSAT);   no_row = the same tree without the mixed row;
                               lvl1  = node 1 only, with the mixed row.     SAT answers: wl.py checks the decoded model against its CNF.
   python3 val_star.py cert.json TMO 'c;n1,n2,n3,n4' ..."""
import sys, json, subprocess, os, time
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD')
import wl, fam
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt'
def solve(J, D, forb, tmo, tag):
    cl, vp, (u, v, N, k, nw) = wl.encode(J, D); extra = 0
    for x in range(N):
        for (a, b, c) in forb:
            if (u[x], v[x]) == (a, b): cl.append([-vp.id(('W', 2, x, c))]); extra += 1
    cnf = '%s/%s_%d.cnf' % (SCR, tag, os.getpid()); sol = cnf + '.sol'
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (vp.top, len(cl)))
        for c_ in cl: f.write(' '.join(map(str, c_)) + ' 0\n')
    t0 = time.time(); subprocess.run([wl.CAD, '-q', '--modelalllits=1', '-t', str(int(tmo)), '-w', sol, cnf], capture_output=True, text=True); res = 'UNKNOWN'
    if os.path.exists(sol):
        L = open(sol).read().split('\n')
        if L[0].startswith('s SAT'):
            M = set(int(t) for l in L[1:] if l.startswith('v') for t in l.split()[1:] if int(t) > 0); assert all(any((l in M) if l > 0 else (-l not in M) for l in c_) for c_ in cl); res = 'SAT'
        elif L[0].startswith('s UNSAT'): res = 'UNSAT'
        os.remove(sol)
    os.remove(cnf); return res, round(time.time() - t0, 1), extra
f = sys.argv[1]; J = json.load(open(f)); tmo = int(sys.argv[2]); forb = [tuple(t[0]) for r in J['mrows'] for t in r['tco']]; assert all(t[1] == -1 for r in J['mrows'] for t in r['tco']) and all(r['node'] == 1 and not r['dco'] for r in J['mrows'])
for spec in sys.argv[3:]:
    c, ls = spec.split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]; assert leaves == sorted(leaves); D = fam.star(c, leaves)
    full = solve(J, D, forb, tmo, 'vs_full'); norow = solve(J, D, [], tmo, 'vs_norow'); lvl1 = solve(dict(J, nodes=J['nodes'][:2]), D, forb, tmo, 'vs_lvl1')
    out = dict(cert=os.path.basename(f), centre=c, leaves=leaves, N=6 * (c + sum(leaves)), full=full[0], full_sec=full[1], unit_clauses=full[2], tree_without_row=norow[0], node1_with_row=lvl1[0])
    open('val_star.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
