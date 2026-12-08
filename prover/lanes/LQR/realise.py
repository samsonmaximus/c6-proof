# realise.py (L-QD): turn a FEASIBLE answer of dq.py into explicit words (tree instances: every node has one parent).
#   MILP over the active nodes with lam = k fixed, the allowed types of the engine's model, D >= 1 on S, every active
#   requirement >= 1, the agreement inequality for every pair whose guard is true (pairs with a false guard are sc
#   because the model's Q is inside an sc mask).  Then rows are written node by node.
import json, itertools, numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
def solve_int(I, model, k, tlim=120, Dfix=None, nodes=None):
    X = [n for n in model['act'] if nodes is None or n in nodes]; ok = model['ok']; Gt = set(map(tuple, model['Gt']))
    idx = {n: np.nonzero(ok[n])[0] for n in X}; cm = {}; col = 0
    for n in X:
        m = np.full(len(ok[n]), -1, dtype=np.int64); m[idx[n]] = col + np.arange(len(idx[n])); cm[n] = m; col += len(idx[n])
    R, Cc, Vv, lo, hi = [], [], [], [], []; nr = 0
    def row(cols, vals, l, h):
        nonlocal nr
        R.extend([nr] * len(cols)); Cc.extend(cols); Vv.extend(vals); lo.append(l); hi.append(h); nr += 1
    S0 = I.T[0]
    for a in range(6):
        row([cm[0][i] for i in range(I.nS) if S0[i, 0] == a], [1] * sum(S0[:, 0] == a), k, k); row([cm[0][i] for i in range(I.nS) if S0[i, 1] == a], [1] * sum(S0[:, 1] == a), k, k)
    for n in X:
        if n == 0: continue
        nd = I.nodes[n]; T = I.T[n]
        for P in nd['parents']:
            pr = I.proj[(n, P)][idx[n]]
            for s in idx[P]:
                sel = idx[n][pr == s]; row([cm[n][t] for t in sel] + [cm[P][s]], [1] * len(sel) + [-1], 0, 0)
        for w in nd['new']:
            x = nd['words'].index(w)
            for c in range(6):
                sel = idx[n][T[idx[n], x] == c]; row([cm[n][t] for t in sel], [1] * len(sel), k, k)
        if nd['req']:
            ti = I.tidx(n, nd['req'])
            if not ok[n][ti]: return None
            row([cm[n][ti]], [1], 1, np.inf)
        for p in I.pairs_at[n]:
            if p in Gt:
                cf = I.coef[p][idx[n]]; nz = np.nonzero(cf)[0]; row([cm[n][idx[n][j]] for j in nz], [int(cf[j]) for j in nz], 0, np.inf)
    lb = np.zeros(col); ub = np.full(col, np.inf); lb[cm[0][np.arange(I.nS)]] = 1
    if Dfix is not None:
        for i in range(I.nS): lb[cm[0][i]] = ub[cm[0][i]] = Dfix[i]
    A = sp.csr_matrix((Vv, (R, Cc)), shape=(nr, col))
    res = milp(np.zeros(col), constraints=LinearConstraint(A, np.array(lo, dtype=float), np.array(hi, dtype=float)), integrality=np.ones(col), bounds=Bounds(lb, ub), options=dict(time_limit=tlim))
    if res.x is None or res.status != 0: return None
    x = np.round(res.x).astype(np.int64)
    return {n: {int(t): int(x[cm[n][t]]) for t in idx[n] if x[cm[n][t]] > 0} for n in X}
def words_of(I, mu, k):
    """rows node by node; returns {word id: string}."""
    N = 6 * k; rt = {0: np.repeat(np.array(sorted(mu[0])), [mu[0][t] for t in sorted(mu[0])])}; assert len(rt[0]) == N
    W = {0: I.T[0][rt[0], 0], 1: I.T[0][rt[0], 1]}
    for n in sorted(mu):
        if n == 0: continue
        nd = I.nodes[n]; assert len(nd['parents']) == 1 and len(nd['new']) == 1; P = nd['parents'][0]; r = np.zeros(N, dtype=np.int64); w = np.zeros(N, dtype=np.int64)
        by = {}
        for t, m in sorted(mu[n].items()): by.setdefault(int(I.proj[(n, P)][t]), []).extend([t] * m)
        for s, lst in by.items():
            rows = np.nonzero(rt[P] == s)[0]; assert len(rows) == len(lst), (n, s)
            r[rows] = lst
        assert set(rt[P]) == set(by)
        rt[n] = r; W[nd['new'][0]] = I.T[n][r, -1]
    return {int(w): ''.join(map(str, v)) for w, v in W.items()}
def dump(I, words, path, extra=None):
    J = dict(S=[list(s) for s in I.S], minagr=I.minagr, nodes=[dict(id=n['id'], words=list(n['words']), parents=n['parents'], req=list(n['req']) if n['req'] else None,
             trig=[n['trig'][0], [int(x) for x in I.T[n['trig'][0]][n['trig'][1]]]] if n['trig'] else None, new=n['new']) for n in I.nodes], words={str(w): s for w, s in words.items()})
    if extra: J.update(extra)
    json.dump(J, open(path, 'w')); return path
