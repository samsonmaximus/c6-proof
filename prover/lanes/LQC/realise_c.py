#!/usr/bin/env python3
"""realise_c.py (L-QC): turn a depth-1 FEASIBLE answer of the universal engine into explicit words and check them by brute force.

  python3 realise_c.py OUT.jsonl MASK [MASK ...]        (36-bit masks of supports)

For each support: run the engine (must answer FEASIBLE), then solve an integer program with lambda = k fixed: D integer >= 1 on S,
for every existing node (a,b,c) an integer measure on the types allowed by the engine's model with marginal D, balance k,
requirement >= 1, and the agreement inequality for every guard that is true in the model.  Rows are then written out.
check() (own code, uses only the words): balance; supp D_uv = S; for every label (a,b,c) with (a,b) in S the word w covers an
(a,b)-row in colour c; no rainbow hexagon on (u, v, w) (search over rows through the three pair supports);
sc(u,w) or agr(u,w) >= agr(u,v), and the same for v.  This is exactly the depth-1 design: nothing is claimed about two
coverage words together.
"""
import sys, json, time, itertools, os
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
import cq

def solve_int(S, inf, k, tlim=90):
    Sc = [s for s in range(36) if S >> s & 1]; nS = len(Sc); cpos = {s: i for i, s in enumerate(Sc)}; act = sorted(int(m) for m in inf['ok'])
    R, Cc, Vv, lo, hi = [], [], [], [], []; nr = 0
    def row(cols, vals, l, h):
        nonlocal nr
        R.extend([nr] * len(cols)); Cc.extend(cols); Vv.extend(vals); lo.append(l); hi.append(h); nr += 1
    for a in range(6):
        row([cpos[s] for s in Sc if s // 6 == a], [1] * sum(s // 6 == a for s in Sc), k, k); row([cpos[s] for s in Sc if s % 6 == a], [1] * sum(s % 6 == a for s in Sc), k, k)
    col = nS; cols = {}
    gu = set(inf['gu']); gv = set(inf['gv'])
    for m in act:
        idx = inf['ok'][m]; c0 = col; col += len(idx); cols[m] = (c0, idx)
        for s in Sc:
            sel = [c0 + j for j, t in enumerate(idx) if t // 6 == s]; row(sel + [cpos[s]], [1] * len(sel) + [-1], 0, 0)
        for c in range(6):
            sel = [c0 + j for j, t in enumerate(idx) if t % 6 == c]; row(sel, [1] * len(sel), k, k)
        rq = int(cq.REQ[m])
        if rq not in idx: return None
        row([c0 + idx.index(rq)], [1], 1, np.inf)
        for flag, cf in ((m in gu, cq.CU), (m in gv, cq.CV)):
            if flag:
                nz = [(c0 + j, int(cf[t])) for j, t in enumerate(idx) if cf[t]]; row([x for x, _ in nz], [y for _, y in nz], 0, np.inf)
    lb = np.zeros(col); lb[:nS] = 1
    A = sp.csr_matrix((Vv, (R, Cc)), shape=(nr, col))
    res = milp(np.zeros(col), constraints=LinearConstraint(A, np.array(lo, dtype=float), np.array(hi, dtype=float)), integrality=np.ones(col), bounds=Bounds(lb, np.full(col, np.inf)), options=dict(time_limit=tlim))
    if res.x is None or res.status != 0: return None
    x = np.round(res.x).astype(np.int64)
    return {s: int(x[cpos[s]]) for s in Sc}, {m: {int(t): int(x[c0 + j]) for j, t in enumerate(idx) if x[c0 + j] > 0} for m, (c0, idx) in cols.items()}

def words_of(D, mu):
    rows = [s for s in sorted(D) for _ in range(D[s])]; u = [s // 6 for s in rows]; v = [s % 6 for s in rows]; W = {}
    for m, d in mu.items():
        by = {}
        for t, n in sorted(d.items()): by.setdefault(t // 6, []).extend([t % 6] * n)
        w = [None] * len(rows); ptr = {s: 0 for s in by}
        for i, s in enumerate(rows): w[i] = by[s][ptr[s]]; ptr[s] += 1
        W[m] = w
    return u, v, W

def is_sc(sup):
    return any(all((a in B) == (b in B) for a, b in sup) or all((a in B) != (b in B) for a, b in sup) for B in itertools.combinations(range(6), 3))

def hexagon(u, v, w):
    """rainbow hexagon on three words: rows x, y, z with u(x), u(y), v(y), v(z), w(z), w(x) distinct (all role assignments are
    equivalent: one row per pair of words)."""
    Puw = set(zip(u, w)); Suv = set(zip(u, v)); Rvw = set(zip(v, w))
    for (c1, c6) in Puw:
        for (c2, c3) in Suv:
            if len({c1, c6, c2, c3}) < 4: continue
            for (c4, c5) in Rvw:
                if len({c1, c6, c2, c3, c4, c5}) == 6: return True
    return False

def check(S, u, v, W):
    N = len(u); t = sum(a == b for a, b in zip(u, v)); rep = dict(N=N, agr_uv=t, words=len(W))
    bal = lambda w: all(w.count(c) == N // 6 for c in range(6))
    rep['balanced'] = bal(u) and bal(v) and all(bal(w) for w in W.values())
    rep['support_exact'] = {6 * a + b for a, b in zip(u, v)} == {s for s in range(36) if S >> s & 1}
    rep['uv_non_sc'] = not is_sc(set(zip(u, v)))
    labels = [(a, b, c) for (a, b, c) in cq.WORDS if S >> (6 * a + b) & 1]
    rep['all_labels_have_a_word'] = sorted(cq.WORDS[m] for m in W) == labels
    rep['coverage'] = all(any(u[x] == a and v[x] == b and w[x] == c for x in range(N)) for m, w in W.items() for (a, b, c) in [cq.WORDS[m]])
    rep['RF_triples_uvw'] = not any(hexagon(u, v, w) for w in W.values())
    rep['rule_of_record_uw_vw'] = all((is_sc(set(zip(o, w))) or sum(p == q for p, q in zip(o, w)) >= t) for w in W.values() for o in (u, v))
    rep['ok'] = all(rep[k] for k in ('balanced', 'support_exact', 'uv_non_sc', 'all_labels_have_a_word', 'coverage', 'RF_triples_uvw', 'rule_of_record_uw_vw'))
    return rep

if __name__ == '__main__':
    out = sys.argv[1]; E = cq.Engine(); os.makedirs('words', exist_ok=True)
    for S in map(int, sys.argv[2:]):
        v, inf = E.kill(S, 120); rec = dict(mask=S, cells=bin(S).count('1'), verdict=v)
        if v == 'FEASIBLE':
            rec['realised'] = False
            for k in (2, 3, 4, 6, 8, 12, 16, 24, 36, 48):
                r = solve_int(S, inf, k)
                if r is None: continue
                u, vv, W = words_of(*r); rep = check(S, u, vv, W); path = 'words/c_%d_L1_N%d.json' % (S, 6 * k)
                json.dump(dict(mask=S, u=''.join(map(str, u)), v=''.join(map(str, vv)), words={'%d%d%d' % cq.WORDS[m]: ''.join(map(str, w)) for m, w in W.items()}), open(path, 'w'))
                rec.update(realised=True, path=path, check=rep); break
        open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
