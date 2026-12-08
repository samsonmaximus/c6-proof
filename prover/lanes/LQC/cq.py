#!/usr/bin/env python3
"""cq.py (L-QC): UNIVERSAL depth-1 measure-coupled engine (DPROOF section 7, built).  Soundness: CPROOF.md.

Objects
  cells      (a,b) in [6]^2, index 6a+b;  s(a,b) = [D_uv(a,b) > 0]  is a Boolean VARIABLE (the support is not fixed).
  words      u, v and 150 level-1 words  w_m,  m <-> (a,b,c), c not in {a,b}:  "w_m is a word of the family with w_m(x) = c on
             some row x of (u,v)-type (a,b)".  w_m exists when s(a,b) holds.
  nodes      (u,v,w_m) only, row-type measure mu_m on the 216 types t = 36x+6y+z  (x = u, y = v, z = w_m);
             the marginal of mu_m on (x,y) is D_uv (the pair matrix is shared by all nodes: "coupled through D").
  Boolean    P_m(x,z) >= supp D_{u,w_m},  R_m(y,z) >= supp D_{v,w_m},  A_m(t) = [mu_m(t) > 0],
             Gu_m = [agr(u,w_m) >= agr(u,v)], Gv_m likewise, 20 sc-selectors for each of the two pairs.
  cuts       exact integer Farkas certificates over several nodes at once; every cut clause is valid for EVERY support
             (guards: -s(cell) for cells with zeta > 0 and for the base cells of the nodes used, +s(cell) where g_0 > 0).
Variable numbering (a convention shared with the verifier; no code is shared):
  s(a,b) = 1 + 6a + b;   word m: base = 37 + 330 m;  P = base + 6x+z;  R = base + 36 + 6y+z;  Gu = base + 72;  Gv = base + 73;
  selu_k = base + 74 + k;  selv_k = base + 94 + k  (k = 0..19);  A(t) = base + 114 + t.
"""
import itertools, time, math, sys, os, pickle
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
import scipy.sparse as sp
from pysat.solvers import Cadical153

C = range(6)
WORDS = [(a, b, c) for a in C for b in C for c in C if c != a and c != b]
WIDX = {w: i for i, w in enumerate(WORDS)}
NW = len(WORDS); VW = 330; NV = 36 + NW * VW
WCELL = np.array([6 * a + b for a, b, c in WORDS]); WCOL = np.array([c for a, b, c in WORDS])
REQ = np.array([36 * a + 6 * b + c for a, b, c in WORDS])
TX, TY, TZ = np.arange(216) // 36, (np.arange(216) // 6) % 6, np.arange(216) % 6
TCELL = np.arange(216) // 6
CU = (TX == TZ).astype(np.int64) - (TX == TY).astype(np.int64)       # agr(u,w) - agr(u,v) per type
CV = (TY == TZ).astype(np.int64) - (TX == TY).astype(np.int64)
BS = [B for B in itertools.combinations(C, 3) if 0 in B]
MASKS = []
for B in BS:
    MASKS.append(frozenset((a, b) for a in C for b in C if (a in B) == (b in B)))
    MASKS.append(frozenset((a, b) for a in C for b in C if (a in B) != (b in B)))
PERM6 = list(itertools.permutations(C))
DIAG = sum(1 << (7 * a) for a in C)


def sv(a, b): return 1 + 6 * a + b
def base(m): return 37 + VW * m
def Avar(m, t): return 37 + VW * m + 114 + t


def base_clauses():
    return [c for L in base_by_label() for c in L]


def base_by_label():
    out = []
    for m, (a, b, c) in enumerate(WORDS):
        cl = []; out.append(cl)
        o = base(m)
        for (p, q, r, d, e, f) in PERM6:        # hexagon: (u,w) row colours (p,f); (u,v) row (q,r); (v,w) row (d,e)
            cl.append([-(o + 6 * p + f), -sv(q, r), -(o + 36 + 6 * d + e)])
        for side in (0, 1):
            G = o + 72 + side; sel = [o + 74 + 20 * side + k for k in range(20)]
            cl.append([G] + sel + [-sv(a, b)])
            for k, M in enumerate(MASKS):
                for x in C:
                    for z in C:
                        if (x, z) not in M: cl.append([-sel[k], -(o + 36 * side + 6 * x + z)])
        for t in range(216):
            x, y, z = t // 36, (t // 6) % 6, t % 6
            cl.append([-(o + 114 + t), o + 6 * x + z]); cl.append([-(o + 114 + t), o + 36 + 6 * y + z]); cl.append([-(o + 114 + t), sv(x, y)])
        cl.append([o + 114 + int(REQ[m]), -sv(a, b)])
    return out


# ---------------------------------------------------------------- the group of order 1440 (colour permutations x swap u<->v)
class Group:
    def __init__(self):
        self.el = [(pi, sw) for pi in PERM6 for sw in (0, 1)]
        n = len(self.el); self.cm = np.zeros((n, 36), dtype=np.int64); self.wm = np.zeros((n, NW), dtype=np.int64); self.tm = np.zeros((n, 216), dtype=np.int64)
        mk = {M: k for k, M in enumerate(MASKS)}
        self.perm = np.zeros((n, NV + 1), dtype=np.int32)
        ar36 = np.arange(36); a36, b36 = ar36 // 6, ar36 % 6
        for g, (pi, sw) in enumerate(self.el):
            p = np.array(pi)
            self.cm[g] = (6 * p[b36] + p[a36]) if sw else (6 * p[a36] + p[b36])
            for m, (a, b, c) in enumerate(WORDS): self.wm[g, m] = WIDX[(pi[b], pi[a], pi[c]) if sw else (pi[a], pi[b], pi[c])]
            self.tm[g] = (36 * p[TY] + 6 * p[TX] + p[TZ]) if sw else (36 * p[TX] + 6 * p[TY] + p[TZ])
            km = [mk[frozenset((pi[x], pi[y]) for x, y in M)] for M in MASKS]
            P = self.perm[g]; P[1:37] = 1 + self.cm[g]
            pq = 6 * p[a36] + p[b36]              # image of a (colour, colour-of-w) cell
            for m in range(NW):
                o = base(m); o2 = base(int(self.wm[g, m]))
                P[o:o + 36] = o2 + (36 if sw else 0) + pq; P[o + 36:o + 72] = o2 + (0 if sw else 36) + pq
                P[o + 72] = o2 + 72 + sw; P[o + 73] = o2 + 73 - sw
                for k in range(20): P[o + 74 + k] = o2 + 74 + 20 * sw + km[k]; P[o + 94 + k] = o2 + 94 - 20 * sw + km[k]
                P[o + 114:o + 330] = o2 + 114 + self.tm[g]
        self.inv = np.zeros(n, dtype=np.int64)
        idx = {e: i for i, e in enumerate(self.el)}
        for g, (pi, sw) in enumerate(self.el):
            ip = [0] * 6
            for i in C: ip[pi[i]] = i
            self.inv[g] = idx[(tuple(ip), sw)]

    def img_mask(self, g, S):
        out = 0
        for i in range(36):
            if S >> i & 1: out |= 1 << int(self.cm[g, i])
        return out

    def all_images(self, S):
        """the 1440 images g(S) of a 36-bit mask, as a uint64 array (vectorised img_mask)."""
        bits = [i for i in range(36) if S >> i & 1]
        if not bits: return np.zeros(len(self.el), dtype=np.uint64)
        return (np.uint64(1) << self.cm[:, bits].astype(np.uint64)).sum(axis=1, dtype=np.uint64)

    def img_lits(self, g, lits):
        return np.sign(lits) * self.perm[g][np.abs(lits)]

    def img_rec(self, g, rec):
        """image of the MULTIPLIERS of a cut (used for certificates of record; the verifier has its own version)."""
        pi, sw = self.el[g]; cm = self.cm[g]
        b, ga = (rec['gamma'], rec['beta']) if sw else (rec['beta'], rec['gamma'])
        b2 = [0] * 6; g2 = [0] * 6
        for a in C: b2[pi[a]] = b[a]; g2[pi[a]] = ga[a]
        out = dict(beta=b2, gamma=g2, zeta={int(cm[s]): v for s, v in rec['zeta'].items()}, nodes={})
        for m, e in rec['nodes'].items():
            al = [0] * 36; y = [0] * 6
            for s in range(36): al[int(cm[s])] = e['alpha'][s]
            for c in C: y[pi[c]] = e['y'][c]
            out['nodes'][int(self.wm[g, m])] = dict(alpha=al, y=y, z=e['z'], wu=e['wv'] if sw else e['wu'], wv=e['wu'] if sw else e['wv'])
        return out


def cut_eval(rec):
    """exact integer evaluation of a cut (DPROOF 7 / CPROOF 2).  Returns (A-literals [(m,t)], pos cells, neg cells, guards [(m,side)])
    or None if a side condition fails or the clause is a tautology."""
    beta, gamma, zeta = rec['beta'], rec['gamma'], rec['zeta']
    if any(v < 0 for v in zeta.values()): return None
    clam = sum(beta) + sum(gamma); Z = sum(zeta.values())
    g0 = [beta[s // 6] + gamma[s % 6] + zeta.get(s, 0) for s in range(36)]
    A = []; guards = []; neg = {s for s, v in zeta.items() if v > 0}
    for m, e in rec['nodes'].items():
        al, y, z, wu, wv = e['alpha'], e['y'], e['z'], e['wu'], e['wv']
        if z < 0 or wu < 0 or wv < 0: return None
        clam += sum(y); Z += z; neg.add(int(WCELL[m]))
        for s in range(36): g0[s] -= al[s]
        g = np.array(al, dtype=object)[TCELL] + np.array(y, dtype=object)[TZ] + wu * CU.astype(object) + wv * CV.astype(object)
        g[REQ[m]] += z
        A += [(m, int(t)) for t in np.nonzero(g > 0)[0]]
        if wu > 0: guards.append((m, 0))
        if wv > 0: guards.append((m, 1))
    if clam < 0 or (Z <= 0 and clam <= 0): return None
    pos = {s for s in range(36) if g0[s] > 0}
    if pos & neg: return None
    return A, sorted(pos), sorted(neg), guards


def clause_of(ev):
    A, pos, neg, guards = ev
    return sorted([Avar(m, t) for m, t in A] + [1 + s for s in pos] + [-(1 + s) for s in neg] + [-(base(m) + 72 + side) for m, side in guards])


class Engine:
    def __init__(self, G=None, verbose=0, fine=True, boost=0):
        self.G = G or Group(); self.verbose = verbose; self.fine = fine; self.pr = {}; self.spent = set(); self.boost = boost; self.deep = os.environ.get('DEEP', '1') == '1'
        # Label selectors (engine device, not part of any certificate): every clause of label m carries the extra literal -a_m,
        # a_m = NV + 1 + m, and all a_m are assumed true.  The UNSAT core then also names the labels used, and the cube is shrunk
        # in a small solver that holds the clauses of these labels only (a sub-formula: UNSAT there implies UNSAT of the whole).
        self.base_l = base_by_label(); self.cut_by = {}
        self.solver = Cadical153(bootstrap_with=[c + [-(NV + 1 + m)] for m in range(NW) for c in self.base_l[m]])
        self.selall = [NV + 1 + m for m in range(NW)]
        self.solver.set_phases([base(m) + i for m in range(NW) for i in range(72)])
        self.recs = []; self.lits = []; self.PM = []; self.NM = []; self.nodes_of = []
        self.keys = set(); self.log = []; self.added = []      # log: (k, g) in the order the clauses entered the solver
        self.nlp = 0; self.nfail = 0; self.stat = {}
        self.static()
        self.nstatic = len(self.recs)

    # ------------------------------------------------------------ cut pool
    def static(self):
        """trivial instances of the cut rule: for a node m and a cell s some type over s is present; every colour of w_m is used."""
        for m in range(NW):
            for s in range(36):
                al = [0] * 36; al[s] = 1
                self.new_cut(dict(beta=[0] * 6, gamma=[0] * 6, zeta={s: 1}, nodes={m: dict(alpha=al, y=[0] * 6, z=0, wu=0, wv=0)}), None, images=False)
            for c in C:
                self.new_cut(dict(beta=[0] * 6, gamma=[0] * 6, zeta={}, nodes={m: dict(alpha=[0] * 36, y=[int(x == c) for x in C], z=0, wu=0, wv=0)}), None, images=False)

    def new_cut(self, rec, S, images=True):
        ev = cut_eval(rec); assert ev is not None
        cl = clause_of(ev); key = tuple(cl)
        k = len(self.recs); self.recs.append(rec); self.lits.append(np.array(cl, dtype=np.int32))
        self.PM.append(sum(1 << s for s in ev[1])); self.NM.append(sum(1 << s for s in ev[2])); self.added.append(set()); self.nodes_of.append(sorted(rec['nodes']))
        n = self._put(k, 0, key)
        if S is not None: self.spent |= set(ev[1]) | set(ev[2])
        if images and S is not None: self.cand_extend(S, [k])
        return n

    def _put(self, k, g, key):
        self.added[k].add(g)
        if key in self.keys: return 0
        labs = tuple(sorted(int(self.G.wm[g, m]) for m in self.nodes_of[k]))
        self.keys.add(key); self.solver.add_clause(list(key) + [-(NV + 1 + m) for m in labs]); self.log.append((k, g))
        self.cut_by.setdefault(labs, []).append(list(key)); return 1

    # ------------------------------------------------------------ lazy symmetric images
    def cand_reset(self, S):
        self.cand = []; self._inv_imgs = self.G.all_images(S)[self.G.inv]
        self.cand_extend(S, range(self.nstatic, len(self.recs)))

    def cand_extend(self, S, ks):
        """images g(cut k) that are not trivially true under the support S (and not yet in the solver) become candidates."""
        ks = list(ks)
        if not ks: return
        PMa = np.array([self.PM[k] for k in ks], dtype=np.uint64); NMa = np.array([self.NM[k] for k in ks], dtype=np.uint64)
        T = self._inv_imgs
        rel = ((PMa[None, :] & T[:, None]) == 0) & ((NMa[None, :] & ~T[:, None]) == 0)
        for g, j in zip(*np.nonzero(rel)):
            k = ks[j]; g = int(g)
            if g in self.added[k]: continue
            self.cand.append((k, g, self.G.img_lits(g, self.lits[k])))

    def cand_scan(self, mv):
        """add every candidate image that is violated by the model; returns the number added."""
        n = 0; keep = []
        for k, g, L in self.cand:
            if g in self.added[k]: continue
            if not np.any(mv[np.abs(L)] == (L > 0)):
                n += self._put(k, g, tuple(sorted(int(x) for x in L)))
            else: keep.append((k, g, L))
        self.cand = keep; return n

    # ------------------------------------------------------------ model -> LP data
    def state(self, S, mv):
        Sb = np.array([(S >> i) & 1 for i in range(36)], dtype=bool); act = [m for m in range(NW) if Sb[WCELL[m]]]
        ok = {}; gu = {}; gv = {}; self.pr = {}
        for m in act:
            o = base(m); P = mv[o:o + 36]; R = mv[o + 36:o + 72]
            pr = P[6 * TX + TZ] & R[6 * TY + TZ]; self.pr[m] = pr
            ok[m] = Sb[TCELL] & pr; gu[m] = bool(mv[o + 72]); gv[m] = bool(mv[o + 73])
        return Sb, act, ok, gu, gv

    def primal(self, Sb, X, ok, gu, gv, want=False):
        self.nlp += 1
        Sc = np.nonzero(Sb)[0]; nS = len(Sc); cpos = np.full(36, -1, dtype=np.int64); cpos[Sc] = np.arange(nS)
        er = [Sc // 6, 6 + Sc % 6]; ec = [1 + np.arange(nS), 1 + np.arange(nS)]; ev = [np.ones(nS), np.ones(nS)]; eb = [1.0] * 12; nr = 12
        ur = [np.arange(nS), np.arange(nS)]; uc = [np.zeros(nS, dtype=np.int64), 1 + np.arange(nS)]; uv = [np.ones(nS), -np.ones(nS)]; nu = nS
        col = 1 + nS; cols = {}; erow = {}; urow = {}; self._dualnodes = None
        for m in X:
            idx = np.nonzero(ok[m])[0]; k = len(idx); c0 = col; col += k; cols[m] = (c0, idx); cc = c0 + np.arange(k)
            if len(np.unique(idx % 6)) < 6: self._dualnodes = [m]; return (False, None) if want else False          # some colour of w_m has no allowed type
            e0 = nr; u0 = nu
            er.append(nr + cpos[idx // 6]); ec.append(cc); ev.append(np.ones(k))
            er.append(nr + np.arange(nS)); ec.append(1 + np.arange(nS)); ev.append(-np.ones(nS)); eb += [0.0] * nS; nr += nS
            er.append(nr + idx % 6); ec.append(cc); ev.append(np.ones(k)); eb += [1.0] * 6; nr += 6
            rq = int(REQ[m]); ur.append([nu]); uc.append([0]); uv.append([1.0])
            if ok[m][rq]: ur.append([nu]); uc.append([c0 + int(np.searchsorted(idx, rq))]); uv.append([-1.0])
            nu += 1
            for flag, cf in ((gu[m], CU), (gv[m], CV)):
                if flag:
                    c = cf[idx]; nz = np.nonzero(c)[0]
                    ur.append(np.full(len(nz), nu)); uc.append(cc[nz]); uv.append(-c[nz].astype(float)); nu += 1
            erow[m] = (e0, nr); urow[m] = (u0, nu)
        Aeq = sp.csr_matrix((np.concatenate(ev), (np.concatenate(er), np.concatenate(ec))), shape=(nr, col))
        Aub = sp.csr_matrix((np.concatenate([np.asarray(x, dtype=float) for x in uv]), (np.concatenate([np.asarray(x, dtype=np.int64) for x in ur]), np.concatenate([np.asarray(x, dtype=np.int64) for x in uc]))), shape=(nu, col))
        cost = np.zeros(col); cost[0] = -1
        res = linprog(cost, A_ub=Aub, b_ub=np.zeros(nu), A_eq=Aeq, b_eq=np.array(eb), bounds=[(0, 1)] + [(0, None)] * (col - 1), method='highs')
        self._dualnodes = None
        if res.status == 2: return (False, None) if want else False
        assert res.status == 0, res.message
        feas = res.x[0] > 1e-7
        if feas and res.x[0] < 1e-5: self.stat['marginal'] = self.stat.get('marginal', 0) + 1
        if not feas and len(X) > 3:
            try:
                de = np.abs(res.eqlin.marginals); du = np.abs(res.ineqlin.marginals)
                self._dualnodes = [m for m in X if de[erow[m][0]:erow[m][1]].max() > 1e-9 or du[urow[m][0]:urow[m][1]].max() > 1e-9]
            except Exception: self._dualnodes = None
        if not want: return feas
        if not feas: return False, None
        sol = dict(eps=float(res.x[0]), D={int(s): float(res.x[1 + i]) for i, s in enumerate(Sc)}, mu={m: {int(t): float(res.x[c0 + j]) for j, t in enumerate(idx) if res.x[c0 + j] > 1e-10} for m, (c0, idx) in cols.items()})
        return True, sol

    # ------------------------------------------------------------ Farkas LP -> exact universal cut
    def farkas(self, Sb, X, ok, gu, gv, univ=True, scale=1.0, pen=1e-3, pen2=2e-2, method='highs-ds', floatonly=False):
        Sc = np.nonzero(Sb)[0]; nS = len(Sc); Ac = np.nonzero(~Sb)[0] if univ else np.zeros(0, dtype=np.int64); nA = len(Ac)
        cpos = np.full(36, -1, dtype=np.int64); cpos[Sc] = np.arange(nS); apos = np.full(36, -1, dtype=np.int64); apos[Ac] = np.arange(nA)
        sp_ = self.spent if self.boost else None       # cells already in the cube of the current kill are cheap, new ones dear
        lo = [-8.0 * scale] * 12 + [0.0] * (nS + nA); hi = [8.0 * scale] * 12 + [1.0] * nS + [None] * nA
        cost = [0.0] * 12 + [1e-4 * (1.0 if (sp_ is None or s in sp_) else self.boost) for s in Sc] + [pen2 * (1.0 if (sp_ is None or s in sp_) else self.boost) for s in Ac]
        oz0 = 12; ot = 12 + nS; col = 12 + nS + nA
        R, Cc, V = [], [], []
        def put(r, c, v): R.append(np.asarray(r, dtype=np.int64)); Cc.append(np.asarray(c, dtype=np.int64)); V.append(np.asarray(v, dtype=float))
        ar36 = np.arange(36)
        put(ar36, ar36 // 6, np.ones(36)); put(ar36, 6 + ar36 % 6, np.ones(36)); put(Sc, oz0 + np.arange(nS), np.ones(nS))
        if nA: put(Ac, ot + np.arange(nA), -np.ones(nA))
        nr = 36; off = {}
        tS = Sb[TCELL]
        for m in X:
            oa = col; oy = col + 36; oz = col + 42; ou = col + 43; ov = col + 44; col += 45
            lo += [-4.0 * scale] * 36 + [-1.0 * scale] * 6 + [0.0, 0.0, 0.0]; hi += [4.0 * scale] * 36 + [1.0 * scale] * 6 + [1.0, 4.0 * scale if gu[m] else 0.0, 4.0 * scale if gv[m] else 0.0]
            cost += [0.0] * 42 + [0.0, 1e-5, 1e-5]
            nal = np.nonzero((tS & ~ok[m]) | (~tS & ~self.pr[m]))[0] if (univ and self.fine) else np.nonzero(tS & ~ok[m])[0]
            osl = col; col += len(nal); lo += [0.0] * len(nal); hi += [None] * len(nal); cost += [pen] * len(nal)
            off[m] = (oa, oy, oz, ou, ov)
            rows = (np.arange(216) if univ else np.nonzero(tS)[0]); rmap = np.full(216, -1, dtype=np.int64); rmap[rows] = nr + np.arange(len(rows))
            put(rmap[rows], oa + TCELL[rows], np.ones(len(rows))); put(rmap[rows], oy + TZ[rows], np.ones(len(rows)))
            put(ar36, oa + ar36, -np.ones(36))
            put([rmap[REQ[m]]], [oz], [1.0])
            nz = rows[CU[rows] != 0]; put(rmap[nz], np.full(len(nz), ou), CU[nz]); nz = rows[CV[rows] != 0]; put(rmap[nz], np.full(len(nz), ov), CV[nz])
            put(rmap[nal], osl + np.arange(len(nal)), -np.ones(len(nal)))
            if nA:
                ta = rows[~tS[rows] & (self.pr[m][rows] if self.fine else True)]; put(rmap[ta], ot + apos[TCELL[ta]], -np.ones(len(ta)))
            nr += len(rows)
        clc = list(range(12)) + [off[m][1] + c for m in X for c in C]
        put(np.full(len(clc), nr), clc, -np.ones(len(clc))); nr += 1
        Aub = sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(Cc))), shape=(nr, col))
        zc = list(range(oz0, oz0 + nS)) + [off[m][2] for m in X]
        Aeq = sp.csr_matrix((np.ones(len(zc)), (np.zeros(len(zc), dtype=np.int64), zc)), shape=(1, col))
        res = linprog(np.array(cost), A_ub=Aub, b_ub=np.zeros(nr), A_eq=Aeq, b_eq=[1.0], bounds=list(zip(lo, hi)), method=method)
        if res.status != 0: return None
        x = res.x
        if floatonly:
            return [m for m in X if np.abs(x[off[m][0]:off[m][0] + 45]).max() > 1e-9]
        for den in (12, 60, 840, 27720, 10 ** 4, 10 ** 6, 10 ** 8):
            f = lambda v: Fr(float(v)).limit_denominator(den)
            vals = [f(x[i]) for i in range(12)] + [max(Fr(0), f(x[oz0 + i])) for i in range(nS)]
            nv_ = {}
            for m in X:
                oa, oy, oz, ou, ov = off[m]
                nv_[m] = [f(x[oa + i]) for i in range(42)] + [max(Fr(0), f(x[oz])), max(Fr(0), f(x[ou])), max(Fr(0), f(x[ov]))]
            L = 1
            for v in vals + [w for l in nv_.values() for w in l]:
                if v != 0: L = L * v.denominator // math.gcd(L, v.denominator)
            I = lambda v: int(v * L)
            rec = dict(beta=[I(v) for v in vals[:6]], gamma=[I(v) for v in vals[6:12]], zeta={int(Sc[i]): I(vals[12 + i]) for i in range(nS) if vals[12 + i] != 0}, nodes={})
            for m in X:
                l = nv_[m]; e = dict(alpha=[I(v) for v in l[:36]], y=[I(v) for v in l[36:42]], z=I(l[42]), wu=I(l[43]), wv=I(l[44]))
                if any(e['alpha'][s] for s in Sc) or any(e['y']) or e['z'] or e['wu'] or e['wv']: rec['nodes'][m] = e
            if not rec['nodes']: continue
            self.fix_absent(rec, Sb, self.pr if self.fine else None)
            ev = cut_eval(rec)
            if ev is None: continue
            A, pos, neg, guards = ev
            if any(Sb[s] for s in pos) or any(not Sb[s] for s in neg): continue          # must be falsified by the support ...
            if any(self.pr[m][t] for m, t in A): continue                                # ... and by the model (A -> P, R)
            return rec
        return None

    @staticmethod
    def fix_absent(rec, Sb, pr=None):
        """exact choice of alpha on the cells OUTSIDE the current support (free multipliers: any choice gives a valid cut).
        coarse (pr None): alpha_m(s) = -max_c (node part of g over s): no type over an absent cell has g > 0, and the cell enters
          the clause only through g_0(s) (literal +s(cell)) if g_0(s) > 0.
        fine: the maximum is taken over the types allowed by P and R in the current model only.  If g_0(s) <= 0 is reachable
          that way the cell gives no s-literal (the types over s with g > 0 are forbidden by P or R in the model); otherwise the
          coarse choice is used for this cell."""
        nodes = rec['nodes']; part = lambda e, x, y, c: e['y'][c] + e['wu'] * (int(x == c) - int(x == y)) + e['wv'] * (int(y == c) - int(x == y))
        for s in range(36):
            if Sb[s]: continue
            x, y = s // 6, s % 6; done = False
            if pr is not None:
                Mf = {m: [part(e, x, y, c) for c in C if pr[m][6 * s + c]] for m, e in nodes.items()}
                free = [m for m in nodes if not Mf[m]]; bg = rec['beta'][x] + rec['gamma'][y]
                tot = bg + sum(max(v) for v in Mf.values() if v)
                if free or tot <= 0:
                    for m, e in nodes.items():
                        if Mf[m]: e['alpha'][s] = -max(Mf[m])
                    if free:           # nodes without any allowed type over s absorb what is needed for g_0(s) <= 0
                        for m in free: nodes[m]['alpha'][s] = -max(part(nodes[m], x, y, c) for c in C)
                        need = bg - sum(e['alpha'][s] for e in nodes.values())
                        if need > 0: nodes[free[0]]['alpha'][s] += need
                    elif tot < 0:      # spare room: lower one alpha (fewer types with g > 0)
                        m0 = next(iter(nodes)); nodes[m0]['alpha'][s] += tot
                    done = True
            if not done:
                for m, e in nodes.items(): e['alpha'][s] = -max(part(e, x, y, c) for c in C)

    # ------------------------------------------------------------ CEGAR on one support
    def kill(self, S, tlimit=60, want_core=True):
        """S: 36-bit mask.  Returns (verdict, info): KILLED (core as (pos, neg) masks) / FEASIBLE (LP solution) / UNKNOWN."""
        t0 = time.process_time(); w0 = time.time(); assum = [(1 + i) if (S >> i) & 1 else -(1 + i) for i in range(36)] + self.selall      # the cap is CPU time of this process
        self.cand_reset(S); it = 0; fcache = set(); ncut0 = len(self.recs); nlog0 = len(self.log); self.spent = set()
        info = lambda **kw: dict(it=it, newcuts=len(self.recs) - ncut0, newclauses=len(self.log) - nlog0, sec=round(time.process_time() - t0, 2), wall=round(time.time() - w0, 2), **kw)
        while True:
            it += 1
            if time.process_time() - t0 > tlimit: return 'UNKNOWN', info()
            if not self.solver.solve(assumptions=assum):
                core = self.solver.get_core() or []
                return 'KILLED', info(core=[l for l in core if abs(l) <= 36], labels=sorted(l - NV - 1 for l in core if l > NV))
            mv = np.zeros(NV + 1, dtype=bool); mv[1:] = np.array(self.solver.get_model()[:NV]) > 0
            if self.cand_scan(mv): continue
            Sb, act, ok, gu, gv = self.state(S, mv); found = 0
            for m in act:                                                     # stage 1: single nodes
                key = (m, ok[m].tobytes(), gu[m], gv[m])
                if key in fcache: continue
                if self.primal(Sb, [m], ok, gu, gv): fcache.add(key); continue
                rec = self._farkas_try(Sb, [m], ok, gu, gv)
                if rec is None: self.nfail += 1; return 'UNKNOWN', info(fail='rounding', X=[m])
                found += self.new_cut(rec, S); self.stat['single'] = self.stat.get('single', 0) + 1
            if found: continue
            feas, sol = self.primal(Sb, act, ok, gu, gv, want=True)                  # stage 2: all active nodes jointly
            if feas: return 'FEASIBLE', info(sol=sol, ok={m: np.nonzero(ok[m])[0].tolist() for m in act}, gu=[m for m in act if gu[m]], gv=[m for m in act if gv[m]])
            X = self.shrink(Sb, act, ok, gu, gv)
            rec = self._farkas_try(Sb, X, ok, gu, gv)
            if rec is None and len(X) < len(act): rec = self._farkas_try(Sb, act, ok, gu, gv)
            if rec is None: self.nfail += 1; return 'UNKNOWN', info(fail='rounding', X=X)
            self.new_cut(rec, S); self.stat['joint'] = self.stat.get('joint', 0) + 1; self.stat['jointsize'] = self.stat.get('jointsize', 0) + len(rec['nodes'])

    def _farkas_try(self, Sb, X, ok, gu, gv):
        for kw in (dict(), dict(scale=50.0), dict(method='highs'), dict(pen=1.0, pen2=1.0), dict(scale=7.0, pen=1e-2), dict(scale=1000.0, method='highs'), dict(pen2=0.0), dict(pen2=0.0, scale=50.0), dict(pen2=0.0, method='highs', scale=1000.0)):
            rec = self.farkas(Sb, X, ok, gu, gv, **kw)
            if rec is not None: return rec
        return None

    def shrink(self, Sb, act, ok, gu, gv):
        cur = list(act)
        used = self._dualnodes                      # nodes with non-zero duals in the joint primal LP just solved (heuristic only)
        if used and len(used) < len(cur) and not self.primal(Sb, used, ok, gu, gv): cur = used
        size = max(1, len(cur) // 2)
        while size >= 1:
            i = 0
            while i < len(cur) and len(cur) > 1:
                trial = cur[:i] + cur[i + size:]
                if trial and not self.primal(Sb, trial, ok, gu, gv): cur = trial
                else: i += size
            size //= 2
        return cur

    # ------------------------------------------------------------ cube = shrunk UNSAT core over the 36 support literals
    def shrink_core(self, core, labels=None, order=None):
        """greedy deletion of support literals.  With `labels` (the labels named by the UNSAT core) the SAT calls are made in a small
        solver holding only the clauses of these labels; otherwise in the main solver."""
        core = list(core); mini = None; extra = self.selall
        if labels:
            L = set(labels); cl = [c for m in labels for c in self.base_l[m]] + [c for labs, lst in self.cut_by.items() if set(labs) <= L for c in lst]
            mini = Cadical153(bootstrap_with=cl); extra = []
            if mini.solve(assumptions=core): mini.delete(); mini = None; extra = self.selall        # cannot happen; fall back to the main solver
        sol = mini or self.solver
        for lit in (order or sorted(core, key=lambda l: (l > 0, abs(l)))):
            if lit not in core: continue
            trial = [l for l in core if l != lit]
            if not sol.solve(assumptions=trial + extra):
                c2 = set(sol.get_core() or []); core = [l for l in trial if l in c2]
        if mini is not None:
            mini.delete()
            if self.deep:          # second pass in the main solver: other labels may refute the supports gained by dropping a literal
                for lit in sorted(core, key=lambda l: (l > 0, abs(l))):
                    if lit not in core: continue
                    trial = [l for l in core if l != lit]
                    if not self.solver.solve(assumptions=trial + self.selall):
                        c2 = set(self.solver.get_core() or []); core = [l for l in trial if l in c2]
        pos = sum(1 << (l - 1) for l in core if l > 0); neg = sum(1 << (-l - 1) for l in core if l < 0)
        return pos, neg

    # ------------------------------------------------------------ certificate for the independent verifier (DATA only)
    def export(self, path, cubes, nlog=None, name='', expect=True):
        """cubes: list of (pos mask, neg mask).  Clauses: the first nlog entries of the clause log (default: all)."""
        import json
        log = self.log[:nlog] if nlog is not None else self.log
        used = sorted({k for k, g in log}); kid = {k: i for i, k in enumerate(used)}
        J = dict(name=name, cuts=[], clauses=[], cubes=[dict(pos=[i for i in range(36) if p >> i & 1], neg=[i for i in range(36) if n >> i & 1]) for p, n in cubes])
        for k in used:
            r = self.recs[k]
            J['cuts'].append(dict(beta=r['beta'], gamma=r['gamma'], zeta=[[int(s), int(v)] for s, v in r['zeta'].items()],
                                  nodes=[dict(m=list(WORDS[m]), alpha=[int(x) for x in e['alpha']], y=[int(x) for x in e['y']], z=int(e['z']), wu=int(e['wu']), wv=int(e['wv'])) for m, e in r['nodes'].items()]))
        for k, g in log: pi, sw = self.G.el[g]; J['clauses'].append([kid[k], list(pi), sw])
        if expect: J['expect'] = [sorted(int(x) for x in self.G.img_lits(g, self.lits[k])) for k, g in log]
        json.dump(J, open(path, 'w')); return path

    # ------------------------------------------------------------ persistence
    def dump(self, path):
        pickle.dump(dict(recs=self.recs[self.nstatic:], log=self.log), open(path + '.tmp', 'wb')); os.replace(path + '.tmp', path)

    def load(self, path):
        """restore the pool and replay the clause log in its original order (certificates refer to prefixes of the log)."""
        J = pickle.load(open(path, 'rb')); assert len(self.recs) == self.nstatic == len(self.log) and J['log'][:self.nstatic] == self.log
        for rec in J['recs']:
            ev = cut_eval(rec); assert ev is not None; cl = clause_of(ev)
            self.recs.append(rec); self.lits.append(np.array(cl, dtype=np.int32)); self.PM.append(sum(1 << s for s in ev[1])); self.NM.append(sum(1 << s for s in ev[2]))
            self.added.append(set()); self.nodes_of.append(sorted(rec['nodes']))
        for k, g in J['log'][self.nstatic:]:
            n = self._put(k, g, tuple(sorted(int(x) for x in self.G.img_lits(g, self.lits[k])))); assert n == 1
        assert self.log == J['log']


def mask_of(cells): return sum(1 << (6 * a + b) for a, b in cells)
def show(S): return '/'.join(''.join('1' if (S >> (6 * a + b)) & 1 else '.' for b in C) for a in C)


if __name__ == '__main__':
    S = int(sys.argv[1]); tl = float(sys.argv[2]) if len(sys.argv) > 2 else 120
    t0 = time.time(); E = Engine(); print('built', round(time.time() - t0, 1), flush=True)
    v, inf = E.kill(S, tl); print(v, {k: x for k, x in inf.items() if k not in ('sol', 'ok', 'gu', 'gv')}, E.stat, 'nlp', E.nlp)
    if v == 'KILLED':
        pos, neg = E.shrink_core(inf['core'], inf['labels']); print('cube pos', show(pos), 'neg', show(neg), 'literals', bin(pos).count('1') + bin(neg).count('1'), round(time.time() - t0, 1))
