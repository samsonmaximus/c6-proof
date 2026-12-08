# rnear.py (L-QR): boundary test at word level.  Given a certificate (instance with hypotheses) and an integer matrix D* (balanced, support S,
#   typically a FEASIBLE answer of the engine for the same tree without / outside the hypotheses), find the integer matrix D with the same
#   line sum, support S, satisfying the hypotheses, at minimum L1 distance from D*, and run the word-level encoder at D (expected UNSAT) and
#   optionally at D* itself with the hypotheses dropped (expected SAT when D* is realisable at this size).
#   python3 rnear.py cert.json 'D*-json' [timeout] [also_star]
import sys, json, os
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import rwl
def nearest(J, Ds):
    S = [tuple(s) for s in J['S']]; n = len(S); k = sum(Ds[0]); hyps = J.get('hyps', [])
    # variables: D (n), e (n) with e >= |D - D*|
    A = np.zeros((12, 2 * n))
    for i, (a, b) in enumerate(S): A[a, i] = 1; A[6 + b, i] = 1
    cons = [LinearConstraint(A, k, k)]
    if hyps:
        H = np.zeros((len(hyps), 2 * n))
        for h, (co, ka) in enumerate(hyps):
            assert ka == 0
            for c, x in co: H[h, S.index(tuple(c))] = x
        cons.append(LinearConstraint(H, 0, np.inf))
    E = np.zeros((2 * n, 2 * n)); lo = np.zeros(2 * n)
    for i, (a, b) in enumerate(S):
        E[i, i] = -1; E[i, n + i] = 1; lo[i] = -Ds[a][b]            # e - D >= -D*
        E[n + i, i] = 1; E[n + i, n + i] = 1; lo[n + i] = Ds[a][b]  # e + D >= D*
    cons.append(LinearConstraint(E, lo, np.inf))
    r = milp(c=np.concatenate([np.zeros(n), np.ones(n)]), constraints=cons, integrality=np.ones(2 * n), bounds=Bounds(np.concatenate([np.ones(n), np.zeros(n)]), np.full(2 * n, k)))
    assert r.status == 0, r.message
    D = [[0] * 6 for _ in range(6)]
    for i, (a, b) in enumerate(S): D[a][b] = int(round(r.x[i]))
    return D, int(round(r.fun))
if __name__ == '__main__':
    J = json.load(open(sys.argv[1])); Ds = json.loads(sys.argv[2]); tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    D, dist = nearest(J, Ds); out = dict(cert=os.path.basename(sys.argv[1]), Dstar=Ds, D=D, L1=dist)
    res, words, rec = rwl.solve(J, D, tmo, tag='rnear'); out['at_D'] = dict(result=res, **rec)
    if res == 'SAT': bad, ex = rwl.check_words(J, words); out['at_D']['bruteforce'] = 'OK' if not bad else bad[:5]; out['at_D']['words'] = [''.join(map(str, w)) for w in words]
    if 'also_star' in sys.argv:
        J2 = dict(J, hyps=[]); res, words, rec = rwl.solve(J2, Ds, tmo, tag='rnear'); out['at_Dstar'] = dict(result=res, **rec)
        if res == 'SAT': bad, ex = rwl.check_words(J2, words); out['at_Dstar']['bruteforce'] = 'OK' if not bad else bad[:5]; out['at_Dstar']['existing_nodes'] = sum(ex.values())
    open(rwl.SCR + '/rnear.jsonl', 'a').write(json.dumps(out) + '\n'); out['at_D'].pop('words', None); print(json.dumps(out))
