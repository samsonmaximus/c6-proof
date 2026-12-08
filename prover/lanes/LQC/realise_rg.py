#!/usr/bin/env python3
"""realise_rg.py (L-QC, round 2): try to turn a depth-2 (design RG) FEASIBLE verdict into explicit words.

  python3 realise_rg.py OUT.jsonl CAP MASK [MASK ...]

For each support: run the universal RG engine (cq2.py); if FEASIBLE, record the feasible pair matrix D of the LP and try:
  1. an integer pair matrix D_int with line sums k close to k * D_LP (k = 4, 6, 8, 12, 16, 24, 36, 48);
  2. for every label (a,b,c) with a != b: an integer measure on the types allowed by the engine's model with marginal D_int
     (as realise_c.py);
  3. for every diagonal colour a: ONE integer measure kappa on the 7-word types (x, y, z_1..z_5) of u, v and the five words of the
     row group, all of whose projections are allowed by the model (label types, pair types of the ten joins), with marginal D_int,
     balance of the five words, the common row (a, a, c_1..c_5) present, and the agreement inequality for every guard that is
     true in the model.  (The LP of the engine only knows the ten pair measures; a joint measure is a stronger demand.)
Then rows are written out and check() tests, using only the words:
  balance; supp D_uv = S; every label covers a row of its base type in its colour; for every diagonal colour a ONE row where
  the five words have their five colours; no rainbow hexagon on (u, v, w) for every label, nor on (u, w, w') and (v, w, w')
  for two words of one row group; sc or agreement >= agr(u,v) for (u,w), (v,w) and for (w, w') in one row group.
A support that passes is a configuration which design RG cannot refute (a failure of the design, not of the engine).
A support for which the attempt fails remains an engine verdict (the LP relaxation is feasible; no words were found).
"""
import sys, json, time, itertools, os
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
import cq2
from cq2 import C, WORDS, WIDX, REQ, JOINS, JIDX, JM, CU, CV

def int_D(S, Dlp, k, tlim=20):
    Sc = [s for s in range(36) if S >> s & 1]; n = len(Sc); R, Cc, V, lo, hi = [], [], [], [], []; nr = 0
    def row(cols, vals, l, h):
        nonlocal nr
        R.extend([nr] * len(cols)); Cc.extend(cols); V.extend(vals); lo.append(l); hi.append(h); nr += 1
    for a in range(6):
        row([i for i, s in enumerate(Sc) if s // 6 == a], [1] * sum(s // 6 == a for s in Sc), k, k); row([i for i, s in enumerate(Sc) if s % 6 == a], [1] * sum(s % 6 == a for s in Sc), k, k)
    for i, s in enumerate(Sc):          # |D - k Dlp| <= e_i
        row([i, n + i], [1, -1], -np.inf, k * Dlp[s]); row([i, n + i], [1, 1], k * Dlp[s], np.inf)
    A = sp.csr_matrix((V, (R, Cc)), shape=(nr, 2 * n)); cost = np.concatenate([np.zeros(n), np.ones(n)])
    res = milp(cost, constraints=LinearConstraint(A, np.array(lo, dtype=float), np.array(hi, dtype=float)), integrality=np.concatenate([np.ones(n), np.zeros(n)]),
               bounds=Bounds(np.concatenate([np.ones(n), np.zeros(n)]), np.full(2 * n, np.inf)), options=dict(time_limit=tlim))
    if res.x is None or res.status != 0: return None
    return {s: int(round(res.x[i])) for i, s in enumerate(Sc)}

def solve_label(D, idx, m, k, gu, gv, tlim=30):
    R, Cc, V, lo, hi = [], [], [], [], []; nr = 0
    def row(cols, vals, l, h):
        nonlocal nr
        R.extend([nr] * len(cols)); Cc.extend(cols); V.extend(vals); lo.append(l); hi.append(h); nr += 1
    for s, d in D.items():
        sel = [i for i, t in enumerate(idx) if t // 6 == s]; row(sel, [1] * len(sel), d, d)
    for c in range(6):
        sel = [i for i, t in enumerate(idx) if t % 6 == c]; row(sel, [1] * len(sel), k, k)
    rq = int(REQ[m])
    if rq not in idx: return None
    row([idx.index(rq)], [1], 1, np.inf)
    for flag, cf in ((gu, CU), (gv, CV)):
        if flag:
            nz = [(i, int(cf[t])) for i, t in enumerate(idx) if cf[t]]; row([x for x, _ in nz], [y for _, y in nz], 0, np.inf)
    A = sp.csr_matrix((V, (R, Cc)), shape=(nr, len(idx)))
    res = milp(np.zeros(len(idx)), constraints=LinearConstraint(A, np.array(lo, dtype=float), np.array(hi, dtype=float)), integrality=np.ones(len(idx)), bounds=Bounds(np.zeros(len(idx)), np.full(len(idx), np.inf)), options=dict(time_limit=tlim))
    if res.x is None or res.status != 0: return None
    x = np.round(res.x).astype(np.int64); return {int(t): int(x[i]) for i, t in enumerate(idx) if x[i] > 0}

def solve_group(S, D, a, k, inf, tlim=90):
    """joint integer measure of u, v and the five words of the diagonal colour a."""
    cs = [c for c in range(6) if c != a]; ms = [WIDX[(a, a, c)] for c in cs]
    okl = [np.zeros(216, dtype=bool) for _ in ms]
    for i, m in enumerate(ms): okl[i][inf['ok'][m]] = True
    okp = {}
    for i, j in itertools.combinations(range(5), 2):
        o = np.zeros(1296, dtype=bool); o[inf['okj'][JIDX[(a, cs[i], cs[j])]]] = True; okp[(i, j)] = o
    Z = np.array(list(itertools.product(range(6), repeat=5)), dtype=np.int64)            # 7776 x 5
    types = []
    for s in D:
        x, y = s // 6, s % 6; keep = np.ones(len(Z), dtype=bool)
        for i in range(5): keep &= okl[i][36 * x + 6 * y + Z[:, i]]
        for (i, j), o in okp.items(): keep &= o[216 * x + 36 * y + 6 * Z[:, i] + Z[:, j]]
        zz = Z[keep]; types.append(np.column_stack([np.full(len(zz), x), np.full(len(zz), y), zz]))
    T = np.concatenate(types); n = len(T)
    if n == 0: return None
    R, Cc, V, lo, hi = [], [], [], [], []; nr = 0
    def row(mask_or_coef, l, h):
        nonlocal nr
        coef = np.asarray(mask_or_coef); nz = np.nonzero(coef)[0]
        R.extend([nr] * len(nz)); Cc.extend(nz.tolist()); V.extend(coef[nz].astype(float).tolist()); lo.append(l); hi.append(h); nr += 1
    for s, d in D.items(): row(((T[:, 0] == s // 6) & (T[:, 1] == s % 6)).astype(int), d, d)
    for i in range(5):
        for c in range(6): row((T[:, 2 + i] == c).astype(int), k, k)
    row((np.all(T == np.array([a, a] + cs), axis=1)).astype(int), 1, np.inf)
    agr = (T[:, 0] == T[:, 1]).astype(int)
    for i, m in enumerate(ms):
        if m in inf['gu']: row((T[:, 0] == T[:, 2 + i]).astype(int) - agr, 0, np.inf)
        if m in inf['gv']: row((T[:, 1] == T[:, 2 + i]).astype(int) - agr, 0, np.inf)
    for i, j in itertools.combinations(range(5), 2):
        if JIDX[(a, cs[i], cs[j])] in inf['gj']: row((T[:, 2 + i] == T[:, 2 + j]).astype(int) - agr, 0, np.inf)
    A = sp.csr_matrix((V, (R, Cc)), shape=(nr, n))
    res = milp(np.zeros(n), constraints=LinearConstraint(A, np.array(lo, dtype=float), np.array(hi, dtype=float)), integrality=np.ones(n), bounds=Bounds(np.zeros(n), np.full(n, np.inf)), options=dict(time_limit=tlim))
    if res.x is None or res.status != 0: return None
    x = np.round(res.x).astype(np.int64); return [(tuple(int(v) for v in T[i]), int(x[i])) for i in np.nonzero(x)[0]], n

def is_sc(sup):
    return any(all((a in B) == (b in B) for a, b in sup) or all((a in B) != (b in B) for a, b in sup) for B in itertools.combinations(range(6), 3))

def hexagon(p, q, r):
    """rows x, y, z with p(x), p(y), q(y), q(z), r(z), r(x) distinct (one row for each pair of words)."""
    Ppr = set(zip(p, r)); Ppq = set(zip(p, q)); Pqr = set(zip(q, r))
    for (c1, c6) in Ppr:
        for (c2, c3) in Ppq:
            if len({c1, c6, c2, c3}) < 4: continue
            for (c4, c5) in Pqr:
                if len({c1, c6, c2, c3, c4, c5}) == 6: return True
    return False

def check(S, u, v, W):
    N = len(u); t = sum(a == b for a, b in zip(u, v)); rep = dict(N=N, agr_uv=t, words=len(W)); agr = lambda p, q: sum(a == b for a, b in zip(p, q))
    bal = lambda w: all(w.count(c) == N // 6 for c in range(6))
    rep['balanced'] = bal(u) and bal(v) and all(bal(w) for w in W.values())
    rep['support_exact'] = {6 * a + b for a, b in zip(u, v)} == {s for s in range(36) if S >> s & 1}
    rep['uv_non_sc'] = not is_sc(set(zip(u, v)))
    rep['all_labels_have_a_word'] = sorted(W) == [(a, b, c) for (a, b, c) in WORDS if S >> (6 * a + b) & 1]
    rep['coverage'] = all(any(u[x] == a and v[x] == b and w[x] == c for x in range(N)) for (a, b, c), w in W.items())
    diag = [a for a in range(6) if S >> (7 * a) & 1]
    rep['one_row_per_diagonal_colour'] = all(any(u[x] == a and v[x] == a and all(W[(a, a, c)][x] == c for c in range(6) if c != a) for x in range(N)) for a in diag)
    rep['RF_uvw'] = not any(hexagon(u, v, w) for w in W.values())
    pairs = [((a, a, c1), (a, a, c2)) for a in diag for c1 in range(6) for c2 in range(c1 + 1, 6) if a not in (c1, c2)]
    rep['RF_u_w_w2_and_v_w_w2'] = not any(hexagon(o, W[p], W[q]) for p, q in pairs for o in (u, v))
    rep['rule_uw_vw'] = all(is_sc(set(zip(o, w))) or agr(o, w) >= t for w in W.values() for o in (u, v))
    rep['rule_w_w2_same_row_group'] = all(is_sc(set(zip(W[p], W[q]))) or agr(W[p], W[q]) >= t for p, q in pairs)
    rep['ok'] = all(v for k, v in rep.items() if k not in ('N', 'agr_uv', 'words'))
    return rep

def realise(S, inf, ks=(4, 6, 8, 12, 16, 24, 36, 48), log=None):
    Dlp = inf['sol']['D']; act = sorted(inf['ok']); notes = []
    # first the line sums k for which k * D_LP is an integer matrix (common denominator q of the LP solution, and 2q, 3q, 4q)
    from fractions import Fraction
    import math
    q = 1
    for x in Dlp.values(): q = q * Fraction(x).limit_denominator(240).denominator // math.gcd(q, Fraction(x).limit_denominator(240).denominator)
    if q <= 240 and all(abs(x * q - round(x * q)) < 1e-6 for x in Dlp.values()):
        ks = tuple(k for k in (q, 2 * q, 3 * q, 4 * q) if 4 <= k <= 240) + tuple(k for k in ks if k % q)
        notes.append('common denominator of the LP matrix: %d' % q)
    for k in ks:
        D = int_D(S, Dlp, k)
        if D is None: notes.append('k=%d: no integer D' % k); continue
        groups = {}; fail = None
        for a in range(6):
            r = solve_group(S, D, a, k, inf)
            if r is None: fail = 'k=%d: row group of colour %d has no joint integer measure for this D' % (k, a); break
            groups[a] = r[0]
        if fail: notes.append(fail); continue
        mu = {}
        for m in act:
            if WORDS[m][0] == WORDS[m][1]: continue
            r = solve_label(D, list(inf['ok'][m]), m, k, m in inf['gu'], m in inf['gv'])
            if r is None: fail = 'k=%d: label %s has no integer measure for this D' % (k, WORDS[m]); break
            mu[m] = r
        if fail: notes.append(fail); continue
        rows = [s for s in sorted(D) for _ in range(D[s])]; u = [s // 6 for s in rows]; v = [s % 6 for s in rows]; W = {}
        for m, d in mu.items():
            by = {}
            for t, n in sorted(d.items()): by.setdefault(t // 6, []).extend([t % 6] * n)
            ptr = {s: 0 for s in by}; w = []
            for s in rows: w.append(by[s][ptr[s]]); ptr[s] += 1
            W[WORDS[m]] = w
        for a, lst in groups.items():
            cs = [c for c in range(6) if c != a]; by = {}
            for typ, n in sorted(lst): by.setdefault(6 * typ[0] + typ[1], []).extend([typ[2:]] * n)
            ptr = {s: 0 for s in by}; cols = [[] for _ in cs]
            for s in rows:
                z = by[s][ptr[s]]; ptr[s] += 1
                for i in range(5): cols[i].append(z[i])
            for i, c in enumerate(cs): W[(a, a, c)] = cols[i]
        return k, u, v, W, notes
    return None, None, None, None, notes

def report(S, vd, inf, out, extra=None):
    rec = dict(mask=S, cells=bin(S).count('1'), design='RG', verdict=vd, sec=inf.get('sec')); rec.update(extra or {})
    if vd == 'FEASIBLE':
        rec['D'] = {'%d%d' % (s // 6, s % 6): round(x, 5) for s, x in inf['sol']['D'].items()}; rec['eps'] = inf['sol']['eps']
        t0 = time.time(); k, u, v, W, notes = realise(S, inf); rec['realise_notes'] = notes; rec['realised'] = k is not None; rec['realise_sec'] = round(time.time() - t0, 1)
        if k is not None:
            rep = check(S, u, v, W); path = 'words/c_%d_RG_N%d.json' % (S, 6 * k)
            json.dump(dict(mask=S, design='RG', u=''.join(map(str, u)), v=''.join(map(str, v)), words={'%d%d%d' % w: ''.join(map(str, x)) for w, x in W.items()}), open(path, 'w'))
            rec.update(path=path, check=rep)
    open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    # python3 realise_rg.py OUT.jsonl CAP MASK [MASK ...]         (solve with the RG engine; env POOL=state_TAG/pool.pkl loads a cut pool)
    # python3 realise_rg.py OUT.jsonl --pkl state_TAG/feas_*.pkl  (models saved by cover.py with SAVEFEAS=1; no solving)
    out = sys.argv[1]; os.makedirs('words', exist_ok=True)
    done = {json.loads(l)['mask'] for l in open(out)} if os.path.exists(out) else set()
    if sys.argv[2] == '--pkl':
        import pickle
        for f in sys.argv[3:]:
            J = pickle.load(open(f, 'rb'))
            if J['mask'] not in done: report(J['mask'], 'FEASIBLE', J['inf'], out, dict(cls=J['cls']))
    else:
        cap = float(sys.argv[2]); E = cq2.Engine(boost=20)
        if os.environ.get('POOL'): E.load(os.environ['POOL'])
        for S in map(int, sys.argv[3:]):
            if S in done: continue
            vd, inf = E.kill(S, cap); report(S, vd, inf, out)
