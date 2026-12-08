# rnearq.py (L-QR): boundary validation of a certificate at word level.
#   1. run the engine on the SAME tree without the hypotheses (cap) -> if FEASIBLE, D* (rational LP solution, scaled to integers;
#      if the scale k exceeds KMAX the solution is replaced by the nearest balanced integer matrix with line sum KMAX);
#   2. rnear: nearest D satisfying the hypotheses at the same line sum -> word level, expected UNSAT;  D* itself without hypotheses -> word level
#      (expected SAT if D* is an exact LP solution realisable at this size; reported, not required).
#   python3 rnearq.py cert.json [kmax=30] [tmo=300]
import sys, json, os
import numpy as np
import dq, rfeasD, rnear, rwl
cert = sys.argv[1]; kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 30; tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 300
J = __import__('rcert').load(cert); S = {tuple(s) for s in J['S']}
I = dq.Inst(S, minagr=J['minagr'], hyps=[])
for n in J['nodes'][1:]: I.add_cov(n['parents'][0], n['req'][:-1], n['req'][-1])
I.finalize(); res, it = I.run(tlimit=120); out = dict(cert=__import__('rcert').name(cert), free=res)
if res == 'FEASIBLE':
    Dd = {'%d%d' % I.S[t]: v for t, v in I.model['sol'][0].items()}; Ds, k, ok = rfeasD.intD(Dd, 60); exact = ok and k <= kmax
    if not exact:
        from scipy.optimize import milp, LinearConstraint, Bounds
        SS = sorted(S); n = len(SS); A = np.zeros((12, 2 * n)); tgt = [Dd['%d%d' % s] * kmax for s in SS]
        for i, (a, b) in enumerate(SS): A[a, i] = 1; A[6 + b, i] = 1
        E = np.zeros((2 * n, 2 * n)); lo = np.zeros(2 * n)
        for i in range(n): E[i, i] = -1; E[i, n + i] = 1; lo[i] = -tgt[i]; E[n + i, i] = 1; E[n + i, n + i] = 1; lo[n + i] = tgt[i]
        r = milp(c=np.concatenate([np.zeros(n), np.ones(n)]), constraints=[LinearConstraint(A, kmax, kmax), LinearConstraint(E, lo, np.inf)],
                 integrality=np.concatenate([np.ones(n), np.zeros(n)]), bounds=Bounds(np.concatenate([np.ones(n), np.zeros(n)]), np.full(2 * n, kmax)))
        Ds = [[0] * 6 for _ in range(6)]
        for i, (a, b) in enumerate(SS): Ds[a][b] = int(round(r.x[i]))
        k = kmax
    out.update(k=k, N=6 * k, Dstar=Ds, Dstar_exact_LP_solution=exact, Dstar_violates_hyps=not all(sum(x * Ds[c[0]][c[1]] for c, x in co) >= 0 for co, ka in J['hyps']))
    D, dist = rnear.nearest(J, Ds); out.update(D=D, L1=dist)
    r1, words, rec = rwl.solve(J, D, tmo, tag='rnearq'); out['at_D'] = dict(result=r1, **rec)
    if r1 == 'SAT': bad, ex = rwl.check_words(J, words); out['at_D']['bruteforce'] = 'OK' if not bad else bad[:5]; out['at_D']['words'] = [''.join(map(str, w)) for w in words]
    J2 = dict(J, hyps=[]); r2, words, rec = rwl.solve(J2, Ds, tmo, tag='rnearq'); out['at_Dstar'] = dict(result=r2, **rec)
    if r2 == 'SAT': bad, ex = rwl.check_words(J2, words); out['at_Dstar']['bruteforce'] = 'OK' if not bad else bad[:5]; out['at_Dstar']['existing_nodes'] = sum(ex.values())
open(rwl.SCR + '/rnearq.jsonl', 'a').write(json.dumps(out) + '\n')
if 'at_D' in out: out['at_D'].pop('words', None)
print(json.dumps(out)[:900], flush=True)
