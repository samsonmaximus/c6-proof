#!/usr/bin/env python3
"""realise_joint.py (L-QC, round 2): second realisation attempt for a support that is FEASIBLE under design RG.
  python3 realise_joint.py OUT.jsonl FEAS.pkl [FEAS.pkl ...]        (FEAS.pkl: dict(mask, inf) as saved by cover.py with SAVEFEAS=1
                                                                      or by this script's --solve mode)
  python3 realise_joint.py OUT.jsonl --solve POOL.pkl MASK [MASK ...] (solve with the RG engine first, save the model next to OUT)
realise_rg.py fixes an integer pair matrix D near the LP solution and then looks for the measures group by group.  Here D is a
variable: ONE integer program with the unknowns D (36 cells), the joint 7-word measure of every diagonal row group, and the
measure of every off-diagonal label, all restricted to the row types that the engine's Boolean model allows.  Line sums k are
tried in the order given by KS.  The words are then written out and tested by realise_rg.check (words only).
If no k works, the same program is solved WITHOUT integrality and with line sum 10^6 (requirements >= 1 are then negligible):
`joint_lp_relaxation_feasible = false` means that for the engine's Boolean model the row groups admit no joint 7-word measure at
all, i.e. this model is cut off by the stronger design in which a row group is one 7-word node (design RG only knows the ten
4-word joins of a group).  It says nothing about other Boolean models of the same support."""
import sys, json, os, time, itertools, pickle
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
import realise_rg as R
from cq2 import WORDS, WIDX, REQ, JIDX, CU, CV
KS = (12, 24, 36, 48, 72, 96)

def joint(S, inf, k, tlim=240, relax=False):
    Sc = [s for s in range(36) if S >> s & 1]; nS = len(Sc); cpos = {s: i for i, s in enumerate(Sc)}
    rows, cols, vals, lo, hi = [], [], [], [], []; nr = 0; col = nS; blocks = {}
    def row(cs, vs, l, h):
        nonlocal nr
        rows.extend([nr] * len(cs)); cols.extend(cs); vals.extend(vs); lo.append(l); hi.append(h); nr += 1
    for a in range(6):
        row([cpos[s] for s in Sc if s // 6 == a], [1] * sum(s // 6 == a for s in Sc), k, k); row([cpos[s] for s in Sc if s % 6 == a], [1] * sum(s % 6 == a for s in Sc), k, k)
    Z = np.array(list(itertools.product(range(6), repeat=5)), dtype=np.int64)
    for a in range(6):                                   # row groups
        cs = [c for c in range(6) if c != a]; ms = [WIDX[(a, a, c)] for c in cs]; okl = []
        for m in ms: o = np.zeros(216, dtype=bool); o[inf['ok'][m]] = True; okl.append(o)
        okp = {}
        for i, j in itertools.combinations(range(5), 2): o = np.zeros(1296, dtype=bool); o[inf['okj'][JIDX[(a, cs[i], cs[j])]]] = True; okp[(i, j)] = o
        T = []
        for s in Sc:
            x, y = s // 6, s % 6; keep = np.ones(len(Z), dtype=bool)
            for i in range(5): keep &= okl[i][36 * x + 6 * y + Z[:, i]]
            for (i, j), o in okp.items(): keep &= o[216 * x + 36 * y + 6 * Z[:, i] + Z[:, j]]
            zz = Z[keep]; T.append(np.column_stack([np.full(len(zz), x), np.full(len(zz), y), zz]))
        T = np.concatenate(T); n = len(T); c0 = col; col += n; blocks[('G', a)] = (c0, T); ar = c0 + np.arange(n)
        for s in Sc:
            sel = ar[(T[:, 0] == s // 6) & (T[:, 1] == s % 6)]; row(list(sel) + [cpos[s]], [1] * len(sel) + [-1], 0, 0)
        for i in range(5):
            for c in range(6): sel = ar[T[:, 2 + i] == c]; row(list(sel), [1] * len(sel), k, k)
        sel = ar[np.all(T == np.array([a, a] + cs), axis=1)]; row(list(sel), [1] * len(sel), 1, np.inf)
        agr = (T[:, 0] == T[:, 1]).astype(int)
        def ineq(coef):
            nz = np.nonzero(coef)[0]; row(list(ar[nz]), list(coef[nz].astype(float)), 0, np.inf)
        for i, m in enumerate(ms):
            if m in inf['gu']: ineq((T[:, 0] == T[:, 2 + i]).astype(int) - agr)
            if m in inf['gv']: ineq((T[:, 1] == T[:, 2 + i]).astype(int) - agr)
        for i, j in itertools.combinations(range(5), 2):
            if JIDX[(a, cs[i], cs[j])] in inf['gj']: ineq((T[:, 2 + i] == T[:, 2 + j]).astype(int) - agr)
    for m in sorted(inf['ok']):                          # off-diagonal labels
        if WORDS[m][0] == WORDS[m][1]: continue
        idx = np.array(inf['ok'][m]); n = len(idx); c0 = col; col += n; blocks[('L', m)] = (c0, idx); ar = c0 + np.arange(n)
        for s in Sc: sel = ar[idx // 6 == s]; row(list(sel) + [cpos[s]], [1] * len(sel) + [-1], 0, 0)
        for c in range(6): sel = ar[idx % 6 == c]; row(list(sel), [1] * len(sel), k, k)
        sel = ar[idx == int(REQ[m])]; row(list(sel), [1] * len(sel), 1, np.inf)
        for flag, cf in ((m in inf['gu'], CU), (m in inf['gv'], CV)):
            if flag: nz = np.nonzero(cf[idx])[0]; row(list(ar[nz]), list(cf[idx][nz].astype(float)), 0, np.inf)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nr, col)); lb = np.zeros(col); lb[:nS] = 1
    res = milp(np.zeros(col), constraints=LinearConstraint(A, np.array(lo, dtype=float), np.array(hi, dtype=float)), integrality=np.zeros(col) if relax else np.ones(col), bounds=Bounds(lb, np.full(col, np.inf)), options=dict(time_limit=tlim))
    info = dict(k=k, variables=col, rows=nr, status=int(res.status), msg=str(res.message)[:60])
    if relax: return None, dict(info, relaxation=True, feasible=bool(res.status == 0 and res.x is not None))
    if res.x is None or res.status != 0: return None, info
    x = np.round(res.x).astype(np.int64); D = {s: int(x[cpos[s]]) for s in Sc}
    rws = [s for s in sorted(D) for _ in range(D[s])]; u = [s // 6 for s in rws]; v = [s % 6 for s in rws]; W = {}
    for key, (c0, T) in blocks.items():
        if key[0] == 'G':
            a = key[1]; cs = [c for c in range(6) if c != a]; by = {}
            for i in np.nonzero(x[c0:c0 + len(T)])[0]: by.setdefault(6 * int(T[i, 0]) + int(T[i, 1]), []).extend([tuple(int(z) for z in T[i, 2:])] * int(x[c0 + i]))
            ptr = {s: 0 for s in by}; cols_ = [[] for _ in cs]
            for s in rws:
                z = by[s][ptr[s]]; ptr[s] += 1
                for i in range(5): cols_[i].append(z[i])
            for i, c in enumerate(cs): W[(a, a, c)] = cols_[i]
        else:
            m = key[1]; by = {}
            for i in np.nonzero(x[c0:c0 + len(T)])[0]: by.setdefault(int(T[i]) // 6, []).extend([int(T[i]) % 6] * int(x[c0 + i]))
            ptr = {s: 0 for s in by}; w = []
            for s in rws: w.append(by[s][ptr[s]]); ptr[s] += 1
            W[WORDS[m]] = w
    return (u, v, W), info

if __name__ == '__main__':
    out = sys.argv[1]; os.makedirs('words', exist_ok=True); done = {json.loads(l)['mask'] for l in open(out)} if os.path.exists(out) else set(); items = []
    if sys.argv[2] == '--solve':
        import cq2
        E = cq2.Engine(boost=20); E.load(sys.argv[3])
        for S in map(int, sys.argv[4:]):
            if S in done: continue
            vd, inf = E.kill(S, 300)
            if vd == 'FEASIBLE': pickle.dump(dict(mask=S, inf=inf), open(os.path.join(os.path.dirname(os.path.abspath(out)), 'feasmodel_%d.pkl' % S), 'wb'))
            items.append((S, vd, inf))
    else:
        for f in sys.argv[2:]:
            J = pickle.load(open(f, 'rb'))
            if J['mask'] not in done: items.append((J['mask'], 'FEASIBLE', J['inf']))
    for S, vd, inf in items:
        rec = dict(mask=S, design='RG', verdict=vd, method='one integer program, D free', attempts=[]); t0 = time.time()
        if vd == 'FEASIBLE':
            rec['D_lp'] = {'%d%d' % (s // 6, s % 6): round(x, 5) for s, x in inf['sol']['D'].items()}
            for k in KS:
                sol, info = joint(S, inf, k); rec['attempts'].append(info)
                if sol is not None:
                    u, v, W = sol; rep = R.check(S, u, v, W); path = 'words/c_%d_RG_N%d.json' % (S, 6 * k)
                    json.dump(dict(mask=S, design='RG', u=''.join(map(str, u)), v=''.join(map(str, v)), words={'%d%d%d' % w: ''.join(map(str, x)) for w, x in W.items()}), open(path, 'w'))
                    rec.update(realised=True, path=path, check=rep); break
                if time.time() - t0 > 900: break
            rec.setdefault('realised', False)
            if not rec['realised']:          # is the joint problem infeasible already without integrality (real-valued measures, N large)?
                _, info = joint(S, inf, 10 ** 6, relax=True); rec['joint_lp_relaxation_feasible'] = info['feasible']
        rec['sec'] = round(time.time() - t0, 1); open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
