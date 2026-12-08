#!/usr/bin/env python3
"""transfer_diag.py (L-QT): diagnosis of the FEASIBLE answers of transfer_s4c.py (Evidence only; nothing here is a certificate).
 (a) mixed row  mu_1(5,5,1) >= m * D(0,0)   (covered mass at least m times the mass of the new cell), theta = 1/K:  feasible?
 (b) word level (L-QD's wl.py): the same tree on S4c with D(0,0) = 1 row at small lambda.
   python3 transfer_diag.py a TL K m [m ...]      |     python3 transfer_diag.py b TMO 'n1,n2,n3,n4' ..."""
import sys, os, json, time
import dq
HERE = os.path.dirname(os.path.abspath(__file__)); S = sorted(dq.parse_S('11111./11..../1.1.../1..1../1...1./.....1'))
base = []
for g in (2, 3, 4): base += [({(0, g): 1, (0, 1): -1}, 0), ({(g, 0): 1, (1, 0): -1}, 0)]
l2 = [((g, g, g), c3) for g in (2, 3, 4) for c3 in (2, 3, 4) if c3 != g]
if sys.argv[1] == 'a':
    tl = float(sys.argv[2]); K = int(sys.argv[3])
    for m in map(int, sys.argv[4:]):
        t0 = time.time(); I = dq.Inst(S, minagr=True, hyps=base + ([({(0, 0): -K}, -1)] if K else [])); p = I.add_cov(0, (5, 5), 1); qs = [I.add_cov(p, sig, c3) for sig, c3 in l2]
        I.add_mrow(p, {(5, 5, 1): 1}, {(0, 0): m}); I.finalize(); res, it = I.run(tlimit=tl); out = dict(test='covered mass >= m * D(0,0)', theta='1/%d' % K if K else 'none', m=m, result=res, cuts=len(I.cuts), sec=round(time.time() - t0, 1))
        if res == 'FEASIBLE':
            sol = I.model['sol']; out['D'] = {'%d%d' % I.S[t]: round(v, 6) for t, v in sol[0].items()}; out['p_types'] = sorted(([list(int(x) for x in I.T[p][t]), round(v, 6)] for t, v in sol.get(p, {}).items()), key=lambda z: -z[1])
        open(os.path.join(HERE, 'transfer.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
else:
    sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD'); import wl
    SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt'
    J = json.load(open('/home/user/erdos811-workspace/prover/lanes/LQD/certs/starlem_51_1234_c2_hand_vcol.json')); tmo = int(sys.argv[2])
    for spec in sys.argv[3:]:
        parts = spec.split(':'); n = [int(x) for x in parts[0].split(',')]; c = int(parts[1]) if len(parts) > 1 else 1; lam = sum(n) + c; D = [[0] * 6 for _ in range(6)]; D[0][0] = c; D[5][5] = lam
        for l in range(1, 5): D[0][l] = D[l][0] = n[l - 1]; D[l][l] = lam - n[l - 1]
        Sx = sorted([a, b] for a in range(6) for b in range(6) if D[a][b]); J1 = dict(J, S=Sx)
        res, words, info = wl.solve(J1, D, tmo, tag='lqt_tr', scr=SCR)
        Jl = dict(J1, nodes=J['nodes'][:2]); res1, w1, info1 = wl.solve(Jl, D, tmo, tag='lqt_tr1', scr=SCR)
        out = dict(test='word level, tree of the S4 certificate', leaves=n, centre=c, lam=lam, N=6 * lam, full_tree=res, level1_only=res1, sec=info['sec'], vars=info['vars'], clauses=info['clauses'])
        if words: out['words'] = words
        open(os.path.join(HERE, 'transfer.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'words'}), flush=True)
        if words: print('   u', words[0]); print('   v', words[1]); print('   p', words[2])
