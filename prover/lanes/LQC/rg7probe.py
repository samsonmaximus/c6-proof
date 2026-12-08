#!/usr/bin/env python3
"""rg7probe.py (L-QC, round 2): ENGINE-LEVEL probe of a stronger design, "RG7": a diagonal row group as ONE 7-word node.
NOT a certificate (float LPs, clauses not re-derived by the verifier); the result is Evidence only.

  python3 rg7probe.py OUT.jsonl POOL.pkl CAP_CPU MASK [MASK ...]

Design RG knows, for the five words w_1..w_5 chosen on one row of type (a,a), only the ten 4-word joins (u,v,w_i,w_j).  A real
configuration has a joint row-type measure kappa_a on the 6^7 types (x,y,z_1..z_5).  Loop for one support S:
  1. the universal RG engine (cq3.py with CONDS=0, cut pool POOL) runs until its model is FEASIBLE for design RG, or S is killed;
  2. for each colour a: LP over D (line sums 1, D(s) >= eps on S) and kappa_a >= 0 on the 7-types all of whose pair projections
     the Boolean model allows (P, R of the five labels, Q12 of the ten joins), with marginal D, balance of the five words, the
     common row (a,a,c_1..c_5) of mass >= eps and the agreement inequalities whose guard is true; maximise eps;
  3. if some group LP has eps = 0: a NOGOOD clause "one of the pair cells that the model forbids must be allowed, or one of the
     true guards must be false" is added for this support (first enlarged block by block - all cells of one label side, of one
     join - as long as the LP stays infeasible, so that the clause is short), and the loop continues;
  4. if all six group LPs are feasible: the integer program of realise_joint.py is tried (words!), then its relaxation.
Verdicts: KILLED-RG7 (the SAT instance with the nogoods is unsatisfiable for S), REALISED (explicit words pass realise_rg.check),
JOINT-FEASIBLE (a model whose group LPs are all feasible, no words found), CAP.
"""
import sys, os, json, time, itertools, pickle
os.environ['CONDS'] = '0'
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import cq3, realise_joint as RJ, realise_rg as R
from cq2 import WIDX, JIDX
Z5 = np.array(list(itertools.product(range(6), repeat=5)), dtype=np.int64)

def group_lp(S, a, P, Rr, Q, gu, gv, gj):
    """P[i], Rr[i]: 6x6 bool (colour of u resp. v, colour of w_i);  Q[(i,j)]: 6x6 bool;  gu[i], gv[i], gj[(i,j)]: bool.  Returns eps."""
    Sc = [s for s in range(36) if S >> s & 1]; nS = len(Sc); cs = [c for c in range(6) if c != a]; T = []
    for s in Sc:
        x, y = s // 6, s % 6; keep = np.ones(len(Z5), dtype=bool)
        for i in range(5): keep &= P[i][x, Z5[:, i]] & Rr[i][y, Z5[:, i]]
        for (i, j), q in Q.items(): keep &= q[Z5[:, i], Z5[:, j]]
        zz = Z5[keep]; T.append(np.column_stack([np.full(len(zz), x), np.full(len(zz), y), zz]))
    T = np.concatenate(T); n = len(T); c0 = 1 + nS; col = c0 + n      # variables: eps, D, kappa
    er, ec, ev, eb = [], [], [], []; nr = 0
    def eq(cols, vals, b):
        nonlocal nr
        er.extend([nr] * len(cols)); ec.extend(cols); ev.extend(vals); eb.append(b); nr += 1
    for l in range(6):
        eq([1 + i for i, s in enumerate(Sc) if s // 6 == l], [1.0] * sum(s // 6 == l for s in Sc), 1.0); eq([1 + i for i, s in enumerate(Sc) if s % 6 == l], [1.0] * sum(s % 6 == l for s in Sc), 1.0)
    cell = 6 * T[:, 0] + T[:, 1]
    for i, s in enumerate(Sc): sel = np.nonzero(cell == s)[0]; eq(list(c0 + sel) + [1 + i], [1.0] * len(sel) + [-1.0], 0.0)
    for i in range(5):
        for c in range(6): sel = np.nonzero(T[:, 2 + i] == c)[0]; eq(list(c0 + sel), [1.0] * len(sel), 1.0)
    ur, uc, uv = [], [], []; nu = 0
    def ub(cols, vals):
        nonlocal nu
        ur.extend([nu] * len(cols)); uc.extend(cols); uv.extend(vals); nu += 1
    for i in range(nS): ub([0, 1 + i], [1.0, -1.0])
    rq = np.nonzero(np.all(T == np.array([a, a] + cs), axis=1))[0]; ub([0] + list(c0 + rq), [1.0] + [-1.0] * len(rq))
    agr = (T[:, 0] == T[:, 1]).astype(int)
    def guard(coef): nz = np.nonzero(coef)[0]; ub(list(c0 + nz), list(-coef[nz].astype(float)))
    for i in range(5):
        if gu[i]: guard((T[:, 0] == T[:, 2 + i]).astype(int) - agr)
        if gv[i]: guard((T[:, 1] == T[:, 2 + i]).astype(int) - agr)
    for (i, j), g in gj.items():
        if g: guard((T[:, 2 + i] == T[:, 2 + j]).astype(int) - agr)
    cost = np.zeros(col); cost[0] = -1
    res = linprog(cost, A_ub=sp.csr_matrix((uv, (ur, uc)), shape=(nu, col)), b_ub=np.zeros(nu), A_eq=sp.csr_matrix((ev, (er, ec)), shape=(nr, col)), b_eq=np.array(eb), bounds=[(0, 1)] + [(0, None)] * (col - 1), method='highs')
    if res.status == 2: return 0.0
    assert res.status == 0, res.message
    return float(res.x[0])

def probe(E, S, cap, log):
    t0 = time.process_time(); nog = 0; nlp = 0; sup = [-(1 + i) if (S >> i) & 1 else (1 + i) for i in range(36)]      # negated support literals
    while True:
        left = cap - (time.process_time() - t0)
        if left <= 0: return dict(verdict='CAP', nogoods=nog)
        vd, inf = E.kill(S, left)
        if vd == 'KILLED': return dict(verdict='KILLED-RG7' if nog else 'KILLED-RG', nogoods=nog, group_lps=nlp)
        if vd != 'FEASIBLE': return dict(verdict='CAP', nogoods=nog, engine=vd, fail=inf.get('fail'))
        mv = np.zeros(cq3.NV3 + 1, dtype=bool); mv[1:] = np.array(E.solver.get_model()[:cq3.NV3]) > 0; bad = None
        for a in range(6):
            if not S >> (7 * a) & 1: continue
            cs = [c for c in range(6) if c != a]; ms = [WIDX[(a, a, c)] for c in cs]; js = {(i, j): JIDX[(a, cs[i], cs[j])] for i, j in itertools.combinations(range(5), 2)}
            P = [mv[int(cq3.LBASE[m]):int(cq3.LBASE[m]) + 36].reshape(6, 6).copy() for m in ms]; Rr = [mv[int(cq3.LBASE[m]) + 36:int(cq3.LBASE[m]) + 72].reshape(6, 6).copy() for m in ms]
            Q = {k: mv[int(cq3.JBASE[j]):int(cq3.JBASE[j]) + 36].reshape(6, 6).copy() for k, j in js.items()}
            gu = [bool(mv[int(cq3.LBASE[m]) + 72]) for m in ms]; gv = [bool(mv[int(cq3.LBASE[m]) + 73]) for m in ms]; gj = {k: bool(mv[int(cq3.JBASE[j]) + 36]) for k, j in js.items()}
            nlp += 1
            if group_lp(S, a, P, Rr, Q, gu, gv, gj) > 1e-7: continue
            # enlarge the allowed sets block by block while the LP stays infeasible
            full = np.ones((6, 6), dtype=bool)
            for i in range(5):
                for arr in (P, Rr):
                    old = arr[i]; arr[i] = full; nlp += 1
                    if group_lp(S, a, P, Rr, Q, gu, gv, gj) > 1e-7: arr[i] = old
            for k in list(Q):
                old = Q[k]; Q[k] = full; nlp += 1
                if group_lp(S, a, P, Rr, Q, gu, gv, gj) > 1e-7: Q[k] = old
            for i in range(5):
                for g in (gu, gv):
                    if g[i]:
                        g[i] = False; nlp += 1
                        if group_lp(S, a, P, Rr, Q, gu, gv, gj) > 1e-7: g[i] = True
            for k in list(gj):
                if gj[k]:
                    gj[k] = False; nlp += 1
                    if group_lp(S, a, P, Rr, Q, gu, gv, gj) > 1e-7: gj[k] = True
            cl = []
            for i, m in enumerate(ms):
                o = int(cq3.LBASE[m]); cl += [o + t for t in range(36) if not P[i].reshape(36)[t]] + [o + 36 + t for t in range(36) if not Rr[i].reshape(36)[t]]
                if gu[i]: cl.append(-(o + 72))
                if gv[i]: cl.append(-(o + 73))
            for k, j in js.items():
                jb = int(cq3.JBASE[j]); cl += [jb + t for t in range(36) if not Q[k].reshape(36)[t]]
                if gj[k]: cl.append(-(jb + 36))
            E.solver.add_clause(cl + sup); nog += 1; bad = a
            log.append(dict(group=a, clause_len=len(cl)))
            break
        if bad is not None: continue
        # all group LPs feasible: words?
        for k in RJ.KS[:4]:
            sol, info = RJ.joint(S, inf, k, tlim=120)
            if sol is not None:
                u, v, W = sol; rep = R.check(S, u, v, W); path = 'words/c_%d_RG7_N%d.json' % (S, 6 * k)
                json.dump(dict(mask=S, design='RG7 probe', u=''.join(map(str, u)), v=''.join(map(str, v)), words={'%d%d%d' % w: ''.join(map(str, x)) for w, x in W.items()}), open(path, 'w'))
                return dict(verdict='REALISED', nogoods=nog, group_lps=nlp, path=path, check=rep)
        _, info = RJ.joint(S, inf, 10 ** 6, relax=True)
        return dict(verdict='JOINT-FEASIBLE', nogoods=nog, group_lps=nlp, all_groups_and_labels_relaxation_feasible=info['feasible'],
                    D={'%d%d' % (s // 6, s % 6): round(x, 5) for s, x in inf['sol']['D'].items()})

if __name__ == '__main__':
    out, pool, cap = sys.argv[1], sys.argv[2], float(sys.argv[3]); E = cq3.Engine(boost=20); E.load(pool); os.makedirs('words', exist_ok=True)
    for S in map(int, sys.argv[4:]):
        log = []; t0 = time.process_time(); rec = probe(E, S, cap, log)
        rec.update(mask=S, cells=bin(S).count('1'), design='RG7 probe (engine level, not certified)', cpu=round(time.process_time() - t0, 1), nogood_lengths=[x['clause_len'] for x in log][:400], nogood_groups=[x['group'] for x in log][:400])
        open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:1500], flush=True)
