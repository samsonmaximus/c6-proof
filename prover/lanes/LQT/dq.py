#!/usr/bin/env python3
"""dq.py (L-QT copy of L-QD's dq.py, md5 32046e921d011980253eac25dd597fdf, plus MIXED ROWS; see TPROOF.md).
Mixed row r = (node n, tv, dv):  sum_tau tv(tau)*mu_n(tau) - sum_s dv(s)*D(s) >= 0   (integer coefficients, homogeneous).
It is a HYPOTHESIS of the instance about the word(s) of node n (TPROOF.md section 2); multiplier theta_r >= 0 in a cut.

Original header:  measure-coupled ("tree-coupled") N-free engine.   See DPROOF.md for the statement each run proves.

Objects
  words      0 = u, 1 = v, 2.. = coverage words (each introduced by exactly one node).
  node       a set of words (sorted tuple, always containing 0 and 1) with a row-type measure mu_n on [6]^words.
             node 0 = root = (u, v), mu_0 = D on S (exact support, D > 0 on S).
             cov node  (add_cov P sigma c): words(P) + one new word w; requirement mu_n(sigma, c) > 0.
                       It is CONDITIONAL on the presence of sigma in mu_P (trigger literal A_P(sigma)) unless P is the
                       root (sigma in S is present) or sigma is the requirement of P.
             join node (add_join): a word set with several parents, no new word (measures of two cov words together).
  coupling   for every parent P of n:  the marginal of mu_n on words(P) equals mu_P exactly.
  Boolean    Q_ij(a,b) (upper bounds of pair supports, (0,1) fixed to S), RF clauses for every triple of words inside a
             node, min-agreement:  G_ij or sc-selector (20 masks)  for every pair inside a node other than (0,1);
             presence variables A_n(tau) -> Q_ij(tau_i,tau_j), A_n(tau) -> A_P(tau|P).
  LP         all measures of the active nodes jointly; SAT proposes, LP checks; an infeasible LP gives an exact
             Farkas certificate = a clause (cut rule, DPROOF.md section 2).
All multipliers of a stored cut are integers; cut_clause() recomputes the clause in exact integer arithmetic.
"""
import itertools, time, json, math, sys, hashlib
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
import scipy.sparse as sp
from pysat.solvers import Cadical153

C = range(6)
BS = [B for B in itertools.combinations(C, 3) if 0 in B]
MASKS = []
for B in BS:
    MASKS.append({(a, b) for a in C for b in C if (a in B) == (b in B)})
    MASKS.append({(a, b) for a in C for b in C if (a in B) != (b in B)})
PERM6 = list(itertools.permutations(C))


class Inst:
    def __init__(self, S, minagr=True, hyps=(), ghyps=(), gcl=()):
        self.S = sorted(S); self.Sset = set(self.S); self.Sidx = {s: i for i, s in enumerate(self.S)}; self.nS = len(self.S)
        self.minagr = minagr
        self.hyps = [({tuple(k): int(v) for k, v in co.items()}, int(ka)) for co, ka in hyps]   # sum co*D >= ka*lam
        # GUARDED candidate facts on D (same form), each with a Boolean guard H_i; gcl = pairs (i,j) of guarded facts that are
        # negatives of each other (coef_i = -coef_j, kappa = 0): at least one of them holds, clause H_i v H_j.
        self.ghyps = [({tuple(k): int(v) for k, v in co.items()}, int(ka)) for co, ka in ghyps]; self.gcl = [tuple(p) for p in gcl]
        for i, j in self.gcl: assert self.ghyps[i][1] == 0 == self.ghyps[j][1] and self.ghyps[i][0] == {k: -v for k, v in self.ghyps[j][0].items()}
        self.nodes = [dict(id=0, words=(0, 1), parents=[], req=None, trig=None, new=[])]
        self.nw = 2; self.wkey = {}; self.byset = {frozenset((0, 1)): 0}
        self.T = {0: np.array(self.S, dtype=np.int64)}; self.proj = {}; self.final = False
        self.mrows = []

    # ------------------------------------------------------------ construction
    def tidx(self, n, tau):
        i = self.Sidx[(tau[0], tau[1])]
        for c in tau[2:]: i = i * 6 + c
        return i

    def _mk_types(self, nid):
        nd = self.nodes[nid]; m = len(nd['words']); r = 6 ** (m - 2)
        T = np.zeros((self.nS * r, m), dtype=np.int64)
        T[:, 0] = np.repeat(np.array([s[0] for s in self.S]), r); T[:, 1] = np.repeat(np.array([s[1] for s in self.S]), r)
        rest = np.array(list(itertools.product(C, repeat=m - 2)), dtype=np.int64).reshape(r, m - 2)
        T[:, 2:] = np.tile(rest, (self.nS, 1)); self.T[nid] = T
        sidx = np.repeat(np.arange(self.nS), r)
        for P in nd['parents']:
            pw = self.nodes[P]['words']; pos = [nd['words'].index(w) for w in pw]; idx = sidx.copy()
            for x in pos[2:]: idx = idx * 6 + T[:, x]
            self.proj[(nid, P)] = idx

    def add_cov(self, P, sigma, c):
        assert not self.final
        pn = self.nodes[P]; sigma = tuple(int(x) for x in sigma); assert len(sigma) == len(pn['words']) and (sigma[0], sigma[1]) in self.Sset
        req = sigma + (int(c),); key = (pn['words'], req)
        if key in self.wkey: return self.byset[frozenset(pn['words'] + (self.wkey[key],))]
        w = self.nw; self.nw += 1; self.wkey[key] = w
        trig = None if (P == 0 or sigma == pn['req']) else (P, self.tidx(P, sigma))
        nid = len(self.nodes); nd = dict(id=nid, words=pn['words'] + (w,), parents=[P], req=req, trig=trig, new=[w])
        self.nodes.append(nd); self.byset[frozenset(nd['words'])] = nid; self._mk_types(nid); return nid

    def add_mrow(self, n, tco, dco):
        """mixed row (hypothesis on the measure of node n):  sum_tau tco[tau]*mu_n(tau) - sum_s dco[s]*D(s) >= 0."""
        assert not self.final and n != 0
        tv = np.zeros(len(self.T[n]), dtype=np.int64); dv = np.zeros(self.nS, dtype=np.int64)
        for tau, x in tco.items(): tv[self.tidx(n, tuple(tau))] += int(x)
        for s_, x in dco.items(): dv[self.Sidx[tuple(s_)]] += int(x)
        self.mrows.append(dict(node=n, tv=tv, dv=dv)); return len(self.mrows) - 1

    def add_join(self, parents, req=None):
        assert not self.final
        words = tuple(sorted(set(w for P in parents for w in self.nodes[P]['words'])))
        if frozenset(words) in self.byset: return self.byset[frozenset(words)]
        nid = len(self.nodes); nd = dict(id=nid, words=words, parents=list(parents), req=tuple(req) if req else None, trig=None, new=[])
        self.nodes.append(nd); self.byset[frozenset(words)] = nid; self._mk_types(nid); return nid

    def closure(self, ns):
        out = set(); st = list(ns)
        while st:
            n = st.pop()
            if n in out: continue
            out.add(n); st += self.nodes[n]['parents']
        return sorted(out)

    def trig_lits(self, ns):
        return sorted({self.Avar(*self.nodes[n]['trig']) for n in self.closure(ns) if self.nodes[n]['trig']})

    # ------------------------------------------------------------ SAT layer
    def q(self, i, j, a, b): return self.Q[(i, j)] + 6 * a + b

    def newvar(self):
        self.nv += 1; return self.nv

    def addcl(self, c):
        self.cl.append(c)
        if self.solver is not None: self.solver.add_clause(c)

    def Avar(self, n, ti):
        key = (n, int(ti))
        if key in self.A: return self.A[key]
        v = self.newvar(); self.A[key] = v; nd = self.nodes[n]; tau = self.T[n][ti]
        for (x, i), (y, j) in itertools.combinations(list(enumerate(nd['words'])), 2):
            if (i, j) != (0, 1): self.addcl([-v, self.q(i, j, int(tau[x]), int(tau[y]))])
        for P in nd['parents']:
            if P != 0: self.addcl([-v, self.Avar(P, self.proj[(n, P)][ti])])
        return v

    def finalize(self):
        self.final = True; self.nv = 0; self.cl = []; self.solver = None; self.Q = {}; self.G = {}; self.sel = {}; self.A = {}; self.home = {}
        triples = set(); self.children = {n['id']: [] for n in self.nodes}
        for nd in self.nodes:
            for P in nd['parents']: self.children[P].append(nd['id'])
            for p in itertools.combinations(nd['words'], 2):
                if p != (0, 1) and p not in self.home: self.home[p] = nd['id']
            triples |= set(itertools.combinations(nd['words'], 3))
        for p in sorted(self.home): self.Q[p] = self.nv + 1; self.nv += 36
        for (i, j, l) in sorted(triples):
            seen = set()
            for (a, b, c, d, e, f) in PERM6:
                lits = []; dead = False
                for (x, y, p_, q_) in ((i, l, a, f), (i, j, b, c), (j, l, d, e)):
                    if (x, y) == (0, 1):
                        if (p_, q_) not in self.Sset: dead = True
                    else: lits.append(-self.q(x, y, p_, q_))
                if dead: continue
                key = tuple(sorted(lits))
                if key not in seen: seen.add(key); self.cl.append(list(key))
        self.trigs = {n['id']: [] for n in self.nodes}
        for nd in self.nodes:
            if nd['trig']:
                P, ti = nd['trig']; self.Avar(P, ti)
                if ti not in self.trigs[P]: self.trigs[P].append(ti)
        if self.minagr:
            for p in sorted(self.home):
                G = self.newvar(); self.G[p] = G; sel = [self.newvar() for _ in range(20)]; self.sel[p] = sel
                self.cl.append([G] + sel + [-t for t in self.trig_lits([self.home[p]])])
                for m, M in enumerate(MASKS):
                    for a in C:
                        for b in C:
                            if (a, b) not in M: self.cl.append([-sel[m], -self.q(p[0], p[1], a, b)])
        for nd in self.nodes[1:]:
            n = nd['id']
            if nd['req']: self.cl.append([self.Avar(n, self.tidx(n, nd['req']))] + [-t for t in self.trig_lits([n])])
        self.ncl0 = len(self.cl); self.cuts = []; self.cutkeys = set(); self.nlp = 0; self.unverified = 0; self.stat = {}
        self.coef = {}
        for p, n in self.home.items():
            T = self.T[n]; w = self.nodes[n]['words']
            self.coef[p] = (T[:, w.index(p[0])] == T[:, w.index(p[1])]).astype(np.int64) - (T[:, 0] == T[:, 1]).astype(np.int64)
        self.pairs_at = {n['id']: [p for p in sorted(self.home) if self.home[p] == n['id']] for n in self.nodes}
        self.hypvec = []; self.nU = len(self.hyps); self.Hv = {}
        for i in range(len(self.ghyps)): self.Hv[self.nU + i] = self.newvar()
        for i, j in self.gcl: self.cl.append([self.Hv[self.nU + i], self.Hv[self.nU + j]])
        self._hact = set(range(self.nU))
        for co, ka in self.hyps + self.ghyps:
            v = np.zeros(self.nS, dtype=np.int64)
            for s, x in co.items(): v[self.Sidx[s]] = x
            self.hypvec.append((v, ka))
        self._auts = None
        Z = lambda: dict(beta=[0] * 6, gamma=[0] * 6, zeta={}, eta={}, nodes={})
        for nd in self.nodes[1:]:          # trivial instances of the cut rule for unconditional 3-word nodes (stored as cuts)
            n = nd['id']
            if nd['parents'] == [0] and len(nd['new']) == 1:
                for si in range(self.nS):
                    r = Z(); r['zeta'][si] = 1; r['nodes'][n] = dict(alpha={0: {si: 1}}, y={}, z=0, w={}); self.add_cut(r, self.cut_clause(r), sym=False)
                for c in C:
                    r = Z(); r['nodes'][n] = dict(alpha={}, y={nd['new'][0]: [int(x == c) for x in C]}, z=0, w={}); self.add_cut(r, self.cut_clause(r), sym=False)
        self.nstatic = len(self.cuts)

    # ------------------------------------------------------------ model -> LP data
    def state(self, M):
        """active nodes, allowed types, true guards for a SAT model M (set of positive literals)."""
        act = {0: True}; ok = {0: np.ones(self.nS, dtype=bool)}
        Qm = {p: np.array([[(self.Q[p] + 6 * a + b) in M for b in C] for a in C]) for p in self.Q}
        for nd in self.nodes[1:]:
            n = nd['id']; a = all(act[P] for P in nd['parents']) and (nd['trig'] is None or self.A[nd['trig']] in M); act[n] = a
            if not a: continue
            T = self.T[n]; o = np.ones(len(T), dtype=bool); w = nd['words']
            for P in nd['parents']:
                if P != 0: o &= ok[P][self.proj[(n, P)]]
            hp = [p for p in itertools.combinations(w, 2) if p != (0, 1) and (len(nd['parents']) != 1 or p[1] in nd['new'])]
            for (i, j) in hp: o &= Qm[(i, j)][T[:, w.index(i)], T[:, w.index(j)]]
            for ti in self.trigs[n]:
                if self.A[(n, ti)] not in M: o[ti] = False
            ok[n] = o
        Gt = {p for p, g in self.G.items() if g in M}
        self._hact = set(range(self.nU)) | {i for i, v in self.Hv.items() if v in M}
        return act, ok, Gt

    # ------------------------------------------------------------ LP (primal)
    def primal(self, X, ok, Gt, want=False):
        self.nlp += 1
        idx = {n: np.nonzero(ok[n])[0] for n in X}; off = {}; col = 1                    # column 0 = eps
        cm = {}
        for n in X:
            off[n] = col; m = np.full(len(ok[n]), -1, dtype=np.int64); m[idx[n]] = col + np.arange(len(idx[n])); cm[n] = m; col += len(idx[n])
        er, ec, ev, eb = [], [], [], []; nr = 0
        S0 = self.T[0]
        er.append(S0[:, 0]); ec.append(off[0] + np.arange(self.nS)); ev.append(np.ones(self.nS))
        er.append(6 + S0[:, 1]); ec.append(off[0] + np.arange(self.nS)); ev.append(np.ones(self.nS)); eb += [1.0] * 12; nr = 12
        for n in X:
            if n == 0: continue
            nd = self.nodes[n]; T = self.T[n]
            for P in nd['parents']:
                KP = len(self.T[P])
                er.append(nr + self.proj[(n, P)][idx[n]]); ec.append(cm[n][idx[n]]); ev.append(np.ones(len(idx[n])))
                er.append(nr + idx[P]); ec.append(cm[P][idx[P]]); ev.append(-np.ones(len(idx[P]))); eb += [0.0] * KP; nr += KP
            for w in nd['new']:
                x = nd['words'].index(w)
                er.append(nr + T[idx[n], x]); ec.append(cm[n][idx[n]]); ev.append(np.ones(len(idx[n]))); eb += [1.0] * 6; nr += 6
        Aeq = sp.csr_matrix((np.concatenate(ev), (np.concatenate(er), np.concatenate(ec))), shape=(nr, col))
        keep = np.diff(Aeq.indptr) > 0; beq = np.array(eb)
        if np.any(~keep & (np.abs(beq) > 0)): return (False, None) if want else False
        Aeq = Aeq[keep]; beq = beq[keep]
        ur, uc, uv, ub = [], [], [], []; nu = 0
        ur.append(np.arange(self.nS)); uc.append(np.zeros(self.nS, dtype=np.int64)); uv.append(np.ones(self.nS))
        ur.append(np.arange(self.nS)); uc.append(off[0] + np.arange(self.nS)); uv.append(-np.ones(self.nS)); ub += [0.0] * self.nS; nu = self.nS
        for n in X:
            if n == 0: continue
            nd = self.nodes[n]
            if nd['req']:
                ti = self.tidx(n, nd['req']); ur.append([nu]); uc.append([0]); uv.append([1.0])
                if ok[n][ti]: ur.append([nu]); uc.append([cm[n][ti]]); uv.append([-1.0])
                ub.append(0.0); nu += 1
            for p in self.pairs_at[n]:
                if p in Gt:
                    cf = self.coef[p][idx[n]]; nz = np.nonzero(cf)[0]
                    ur.append(np.full(len(nz), nu)); uc.append(cm[n][idx[n]][nz]); uv.append(-cf[nz].astype(float)); ub.append(0.0); nu += 1
        for h, (v, ka) in enumerate(self.hypvec):
            if h not in self._hact: continue
            nz = np.nonzero(v)[0]; ur.append(np.full(len(nz), nu)); uc.append(off[0] + nz); uv.append(-v[nz].astype(float)); ub.append(-float(ka)); nu += 1
        for r in self.mrows:                     # mixed rows of the nodes of X:  -tv.mu_n + dv.D <= 0
            n = r['node']
            if n not in off: continue
            tvv = r['tv'][idx[n]]; nz = np.nonzero(tvv)[0]; dz = np.nonzero(r['dv'])[0]
            ur.append(np.full(len(nz) + len(dz), nu)); uc.append(np.concatenate([cm[n][idx[n]][nz], off[0] + dz])); uv.append(np.concatenate([-tvv[nz].astype(float), r['dv'][dz].astype(float)])); ub.append(0.0); nu += 1
        Aub = sp.csr_matrix((np.concatenate(uv), (np.concatenate(ur), np.concatenate(uc))), shape=(nu, col))
        cost = np.zeros(col); cost[0] = -1
        res = linprog(cost, A_ub=Aub, b_ub=np.array(ub), A_eq=Aeq, b_eq=beq, bounds=[(0, 1)] + [(0, None)] * (col - 1), method='highs')
        if res.status == 2: return (False, None) if want else False
        assert res.status == 0, res.message
        feas = res.x[0] > 1e-7
        if feas and res.x[0] < 1e-5: self.stat['marginal'] = self.stat.get('marginal', 0) + 1
        if not want: return feas
        sol = {n: {int(t): float(res.x[cm[n][t]]) for t in idx[n] if res.x[cm[n][t]] > 1e-9} for n in X} if feas else None
        return feas, sol

    # ------------------------------------------------------------ LP (Farkas) -> exact cut
    def farkas(self, X, ok, Gt, scale=1.0, pen=1e-3, method='highs-ds'):
        Xs = set(X); col = 0
        ob = col; col += 6; og = col; col += 6; oz0 = col; col += self.nS; oh = col; col += len(self.hypvec)
        oa, oy, oz, ow, osl = {}, {}, {}, {}, {}
        lo, hi, cost = [-8.0 * scale] * 12 + [0.0] * (self.nS + len(self.hypvec)), [8.0 * scale] * 12 + [1.0] * self.nS + [(8.0 * scale if h in self._hact else 0.0) for h in range(len(self.hypvec))], [0.0] * (12 + self.nS) + [(0.0 if h < self.nU else 1e-5) for h in range(len(self.hypvec))]
        def alloc(k, l, h, c):
            nonlocal col
            o = col; col += k; lo.extend([l] * k); hi.extend([h] * k); cost.extend([c] * k); return o
        nal = {}
        for n in X:
            if n == 0: continue
            nd = self.nodes[n]
            for P in nd['parents']: oa[(n, P)] = alloc(len(self.T[P]), -4.0 * scale, 4.0 * scale, 0.0)
            for w in nd['new']: oy[(n, w)] = alloc(6, -1.0 * scale, 1.0 * scale, 0.0)
            if nd['req']: oz[n] = alloc(1, 0.0, 1.0, 0.0)
            for p in self.pairs_at[n]:
                if p in Gt: ow[p] = alloc(1, 0.0, 4.0 * scale, 1e-5)
            nal[n] = np.nonzero(~ok[n])[0]; osl[n] = alloc(len(nal[n]), 0.0, None, pen)
        ot = {ri: alloc(1, 0.0, 8.0 * scale, 0.0) for ri, r in enumerate(self.mrows) if r['node'] in Xs}
        r_, c_, v_ = [], [], []; nr = 0
        def put(r, c, v): r_.append(np.asarray(r, dtype=np.int64)); c_.append(np.asarray(c, dtype=np.int64)); v_.append(np.asarray(v, dtype=float))
        S0 = self.T[0]; ar = np.arange(self.nS)
        put(ar, ob + S0[:, 0], np.ones(self.nS)); put(ar, og + S0[:, 1], np.ones(self.nS)); put(ar, oz0 + ar, np.ones(self.nS))
        for h, (v, ka) in enumerate(self.hypvec):
            nz = np.nonzero(v)[0]; put(nz, np.full(len(nz), oh + h), v[nz])
        rb = {0: 0}; nr = self.nS
        for n in X:
            if n == 0: continue
            rb[n] = nr; nr += len(self.T[n])
        for n in X:
            if n == 0: continue
            nd = self.nodes[n]; T = self.T[n]; K = len(T); ar = rb[n] + np.arange(K)
            for P in nd['parents']:
                put(ar, oa[(n, P)] + self.proj[(n, P)], np.ones(K))
                KP = len(self.T[P]); put(rb[P] + np.arange(KP), oa[(n, P)] + np.arange(KP), -np.ones(KP))
            for w in nd['new']: put(ar, oy[(n, w)] + T[:, nd['words'].index(w)], np.ones(K))
            if nd['req']: put([rb[n] + self.tidx(n, nd['req'])], [oz[n]], [1.0])
            for p in self.pairs_at[n]:
                if p in Gt:
                    cf = self.coef[p]; nz = np.nonzero(cf)[0]; put(rb[n] + nz, np.full(len(nz), ow[p]), cf[nz])
            put(rb[n] + nal[n], osl[n] + np.arange(len(nal[n])), -np.ones(len(nal[n])))
        for ri, o in ot.items():                 # theta_r:  + tv in g_n,  - dv in g_0
            r = self.mrows[ri]; nz = np.nonzero(r['tv'])[0]; put(rb[r['node']] + nz, np.full(len(nz), o), r['tv'][nz])
            dz = np.nonzero(r['dv'])[0]; put(dz, np.full(len(dz), o), -r['dv'][dz])
        # -c_lam <= 0
        cl_cols = list(range(ob, ob + 12)) + [o + c for o in oy.values() for c in C]
        put(np.full(len(cl_cols), nr), cl_cols, -np.ones(len(cl_cols)))
        for h, (v, ka) in enumerate(self.hypvec):
            if ka: put([nr], [oh + h], [-float(ka)])
        nr += 1
        Aub = sp.csr_matrix((np.concatenate(v_), (np.concatenate(r_), np.concatenate(c_))), shape=(nr, col))
        zc = list(range(oz0, oz0 + self.nS)) + list(oz.values())
        Aeq = sp.csr_matrix((np.ones(len(zc)), (np.zeros(len(zc), dtype=np.int64), zc)), shape=(1, col))
        res = linprog(np.array(cost), A_ub=Aub, b_ub=np.zeros(nr), A_eq=Aeq, b_eq=[1.0], bounds=list(zip(lo, hi)), method=method)
        if res.status != 0: return None
        x = res.x
        for den in (12, 60, 840, 27720, 10 ** 4, 10 ** 6, 10 ** 8):
            f = lambda v: Fr(float(v)).limit_denominator(den)
            fr = {}
            def grab(o, k, nonneg=False):
                out = [f(x[o + i]) for i in range(k)]
                return [max(Fr(0), v) for v in out] if nonneg else out
            R = dict(beta=grab(ob, 6), gamma=grab(og, 6), zeta=grab(oz0, self.nS, True), eta=grab(oh, len(self.hypvec), True), nodes={}, theta={ri: grab(o, 1, True)[0] for ri, o in ot.items()})
            for n in X:
                if n == 0: continue
                nd = self.nodes[n]; e = dict(alpha={}, y={}, z=Fr(0), w={})
                for P in nd['parents']: e['alpha'][P] = grab(oa[(n, P)], len(self.T[P]))
                for w in nd['new']: e['y'][w] = grab(oy[(n, w)], 6)
                if nd['req']: e['z'] = grab(oz[n], 1, True)[0]
                for p in self.pairs_at[n]:
                    if p in Gt: e['w'][p] = grab(ow[p], 1, True)[0]
                R['nodes'][n] = e
            rec = self.to_int(R)
            if rec is None: continue
            cc = self.cut_clause(rec)
            if cc is None: continue
            types, guards, trg = cc
            if any(ok[n][t] for n, t in types if n in Xs): continue
            return rec, cc
        return None

    def to_int(self, R):
        vals = list(R['beta']) + list(R['gamma']) + list(R['zeta']) + list(R['eta']) + list(R.get('theta', {}).values())
        for e in R['nodes'].values():
            for a in e['alpha'].values(): vals += a
            for y in e['y'].values(): vals += y
            vals.append(e['z']); vals += list(e['w'].values())
        L = 1
        for v in vals:
            if v != 0: L = L * v.denominator // math.gcd(L, v.denominator)
        I = lambda v: int(v * L)
        rec = dict(beta=[I(v) for v in R['beta']], gamma=[I(v) for v in R['gamma']], zeta={i: I(v) for i, v in enumerate(R['zeta']) if v != 0},
                   eta={i: I(v) for i, v in enumerate(R['eta']) if v != 0}, nodes={}, theta={ri: I(v) for ri, v in R.get('theta', {}).items() if v != 0})
        for n, e in R['nodes'].items():
            d = dict(alpha={P: {i: I(v) for i, v in enumerate(a) if v != 0} for P, a in e['alpha'].items()},
                     y={w: [I(v) for v in y] for w, y in e['y'].items() if any(v != 0 for v in y)}, z=I(e['z']), w={p: I(v) for p, v in e['w'].items() if v != 0})
            d['alpha'] = {P: a for P, a in d['alpha'].items() if a}
            if d['alpha'] or d['y'] or d['z'] or d['w']: rec['nodes'][n] = d
        return rec

    def cut_clause(self, rec):
        """exact integer evaluation of a cut.  Returns (types [(n, tidx)] with g > 0, guard pairs, trigger literals) or None."""
        if any(v < 0 for v in rec['zeta'].values()) or any(v < 0 for v in rec['eta'].values()): return None
        ztot = sum(rec['zeta'].values()); clam = sum(rec['beta']) + sum(rec['gamma']) + sum(v * self.hypvec[h][1] for h, v in rec['eta'].items())
        g = {0: np.array([rec['beta'][a] + rec['gamma'][b] for (a, b) in self.S], dtype=object)}
        for i, v in rec['zeta'].items(): g[0][i] += v
        for h, v in rec['eta'].items(): g[0] = g[0] + v * self.hypvec[h][0].astype(object)
        guards = []
        for n, e in rec['nodes'].items():
            nd = self.nodes[n]; T = self.T[n]
            if n not in g: g[n] = np.zeros(len(T), dtype=object)
            for P, a in e['alpha'].items():
                assert P in nd['parents']
                av = np.zeros(len(self.T[P]), dtype=object)
                for i, v in a.items(): av[i] = v
                g[n] = g[n] + av[self.proj[(n, P)]]
                if P not in g: g[P] = np.zeros(len(self.T[P]), dtype=object)
                g[P] = g[P] - av
            for w, y in e['y'].items():
                assert w in nd['new']; clam += sum(y); g[n] = g[n] + np.array(y, dtype=object)[T[:, nd['words'].index(w)]]
            if e['z']:
                if e['z'] < 0 or not nd['req']: return None
                ztot += e['z']; g[n][self.tidx(n, nd['req'])] += e['z']
            for p, v in e['w'].items():
                if v < 0 or self.home.get(p) != n or p not in self.G: return None
                g[n] = g[n] + v * self.coef[p].astype(object); guards.append(p)
        for ri, v in rec.get('theta', {}).items():          # mixed rows
            if v < 0: return None
            r = self.mrows[ri]; n = r['node']
            if n not in g: g[n] = np.zeros(len(self.T[n]), dtype=object)
            g[n] = g[n] + v * r['tv'].astype(object); g[0] = g[0] - v * r['dv'].astype(object)
        if clam < 0 or (ztot <= 0 and clam <= 0): return None
        if np.any(g[0] > 0): return None
        types = [(n, int(t)) for n in sorted(g) if n != 0 for t in np.nonzero(g[n] > 0)[0]]
        return types, sorted(guards), sorted(h for h, v in rec['eta'].items() if v > 0 and h >= self.nU)

    def add_cut(self, rec, cc, sym=True):
        types, guards, hg = cc; used = sorted(set(rec['nodes']) | {self.mrows[ri]['node'] for ri, v in rec.get('theta', {}).items() if v})
        def put(types, guards, used, hg):
            clause = sorted([self.Avar(n, t) for n, t in types] + [-self.G[p] for p in guards] + [-t for t in self.trig_lits(used)] + [-self.Hv[h] for h in hg]); key = tuple(clause)
            if key in self.cutkeys: return 0
            self.cutkeys.add(key); self.addcl(clause); return 1
        k = put(types, guards, used, hg)
        if not k: return 0
        self.cuts.append((rec, bool(sym)))
        if sym:
            for h in self.auts()[1:]:
                nm, tm, wm = h['nm'], h['tm'], h['wm']
                k += put([(nm[n], int(tm[n][t])) for n, t in types], [tuple(sorted((wm[p[0]], wm[p[1]]))) for p in guards], [nm[n] for n in used], [h['hm'][x] for x in hg])
        return k

    # ------------------------------------------------------------ symmetry
    def auts(self):
        if self._auts is not None: return self._auts
        out = []
        for pi in PERM6:
            for sw in (0, 1):
                img = {((pi[b], pi[a]) if sw else (pi[a], pi[b])) for a, b in self.S}
                if img != self.Sset: continue
                h = self._mk_aut(pi, sw)
                if h is not None: out.append(h)
        if not out or out[0]['pi'] != tuple(C) or out[0]['sw']: out = [self._mk_aut(tuple(C), 0)] + [h for h in out if not (h['pi'] == tuple(C) and not h['sw'])]
        self._auts = out; return out

    def _mk_aut(self, pi, sw):
        wm = {0: 1, 1: 0} if sw else {0: 0, 1: 1}; nm = {0: 0}; tm = {}
        def timg(n, n2):
            """type index map node n -> node n2."""
            T = self.T[n]; w = self.nodes[n]['words']; w2 = self.nodes[n2]['words']; pim = np.array(pi)
            cols = {wm[x]: pim[T[:, i]] for i, x in enumerate(w)}
            idx = np.array([self.Sidx[(int(a), int(b))] for a, b in zip(cols[0], cols[1])], dtype=np.int64)
            for x in w2[2:]: idx = idx * 6 + cols[x]
            return idx
        for nd in self.nodes[1:]:
            n = nd['id']
            if nd['new']:
                P = nd['parents'][0]; w = nd['new'][0]; pw = self.nodes[P]['words']
                if P not in nm: return None
                d = {wm[x]: pi[c] for x, c in zip(pw, nd['req'][:-1])}; w2s = tuple(sorted(d)); key = (w2s, tuple(d[x] for x in w2s) + (pi[nd['req'][-1]],))
                if key not in self.wkey: return None
                wm[w] = self.wkey[key]
            fs = frozenset(wm[x] for x in nd['words'])
            if fs not in self.byset: return None
            nm[n] = self.byset[fs]
        if sorted(nm.values()) != list(range(len(self.nodes))): return None
        for n in nm: tm[n] = timg(n, nm[n])
        hm = []                                   # the hypotheses must be permuted among themselves
        for cls, base in ((self.hyps, 0), (self.ghyps, len(self.hyps))):       # unguarded -> unguarded, guarded -> guarded
            for co, ka in cls:
                im = ({((pi[b], pi[a]) if sw else (pi[a], pi[b])): x for (a, b), x in co.items()}, ka)
                if im not in cls: return None
                hm.append(base + cls.index(im))
        rm = []                                   # the mixed rows must be permuted among themselves
        for r in self.mrows:
            n2 = nm[r['node']]; tv2 = np.zeros_like(r['tv']) if len(self.T[n2]) == len(r['tv']) else None
            if tv2 is None: return None
            tv2[tm[r['node']]] = r['tv']; dv2 = np.zeros_like(r['dv']); dv2[tm[0]] = r['dv']
            hit = [j for j, r2 in enumerate(self.mrows) if r2['node'] == n2 and np.array_equal(r2['tv'], tv2) and np.array_equal(r2['dv'], dv2)]
            if not hit: return None
            rm.append(hit[0])
        return dict(pi=tuple(pi), sw=sw, wm=wm, nm=nm, tm=tm, hm=hm, rm=rm)

    def image(self, h, rec):
        pi, sw, wm, nm, tm = h['pi'], h['sw'], h['wm'], h['nm'], h['tm']
        b, g = (rec['gamma'], rec['beta']) if sw else (rec['beta'], rec['gamma'])
        b2 = [0] * 6; g2 = [0] * 6
        for a in C: b2[pi[a]] = b[a]; g2[pi[a]] = g[a]
        out = dict(beta=b2, gamma=g2, zeta={int(tm[0][i]): v for i, v in rec['zeta'].items()}, eta={h['hm'][i]: v for i, v in rec['eta'].items()}, nodes={}, theta={h['rm'][ri]: v for ri, v in rec.get('theta', {}).items()})
        for n, e in rec['nodes'].items():
            d = dict(alpha={nm[P]: {int(tm[P][i]): v for i, v in a.items()} for P, a in e['alpha'].items()}, y={}, z=e['z'], w={})
            for w, y in e['y'].items():
                y2 = [0] * 6
                for c in C: y2[pi[c]] = y[c]
                d['y'][wm[w]] = y2
            for p, v in e['w'].items(): d['w'][tuple(sorted((wm[p[0]], wm[p[1]])))] = v
            out['nodes'][nm[n]] = d
        return out

    # ------------------------------------------------------------ CEGAR
    def check_sets(self, act):
        """node sets to test, small to large: chains, then top-level groups, then everything."""
        A = [n for n in range(len(self.nodes)) if act[n]]
        st1 = [tuple(self.closure([n])) for n in A if n != 0]
        tops = [n for n in A if self.nodes[n]['parents'] == [0]]
        desc = {t: set() for t in tops}
        for n in A:
            cl = self.closure([n])
            for t in tops:
                if t in cl: desc[t].add(n)
        st2 = [tuple(self.closure(sorted(d))) for d in desc.values()]
        st3 = [tuple(A)]
        return st1, st2, st3, st2

    def run(self, tlimit=600, verbose=False, sym=True, trig_phase=False, log=None):
        t0 = time.time(); S = Cadical153(bootstrap_with=self.cl); self.solver = S
        ph = [self.Q[p] + i for p in self.Q for i in range(36)]
        ph += [(1 if trig_phase else -1) * self.A[(P, ti)] for P in self.trigs for ti in self.trigs[P]]
        S.set_phases(ph); it = 0; fcache = set()
        while True:
            it += 1
            if time.time() - t0 > tlimit: return 'UNKNOWN', it
            if not S.solve(): return 'INFEASIBLE', it
            M = set(l for l in S.get_model() if l > 0); act, ok, Gt = self.state(M)
            st1, st2, st3, groups = self.check_sets(act); found = 0; bad = set(); covered = set()
            def key(X):
                h = hashlib.md5()
                for n in X: h.update(ok[n].tobytes())
                return (X, h.hexdigest(), tuple(sorted(p for p in Gt if self.home[p] in X)), tuple(sorted(self._hact)))
            def handle(X):
                nonlocal found
                fk = self.farkas(list(X), ok, Gt)
                for kw in (dict(scale=50.0), dict(method='highs'), dict(pen=1.0), dict(scale=7.0, pen=1e-2), dict(scale=1000.0, method='highs')):
                    if fk is None: fk = self.farkas(list(X), ok, Gt, **kw)
                if fk is None:
                    self.unverified += 1
                    clause = [-self.G[p] for p in Gt if self.home[p] in X] + [-t for t in self.trig_lits(list(X))] + [-self.Hv[h] for h in self._hact if h >= self.nU]
                    for n in X:
                        if n: clause += [self.Avar(n, int(t)) for t in np.nonzero(~ok[n])[0]]
                    self.addcl(clause); found += 1; self.unver_clauses = getattr(self, 'unver_clauses', []) + [clause]
                else:
                    found += self.add_cut(fk[0], fk[1], sym=sym)
                    if sym:            # the images of this cut already deal with the image chains in this iteration
                        for h in self.auts()[1:]: covered.add(max([h['nm'][n] for n in fk[0]['nodes']] or [0]))      # L-QR patch: a root-only cut has no node
            for stage, sets in ((1, st1), (2, st2), (3, st3)):
                seen = set()
                for X in sets:
                    if X in seen or any(set(B) <= set(X) for B in bad) or (stage < 3 and X[-1] in covered): continue
                    seen.add(X); k = key(X)
                    if k in fcache: continue
                    if self.primal(list(X), ok, Gt): fcache.add(k); continue
                    if stage == 3:      # shrink: groups touched by a Farkas vector of the whole set, then deletion among those
                        G_ = [set(g) for g in groups]; cur = list(range(len(G_)))
                        fk0 = self.farkas(list(X), ok, Gt) if len(G_) > 3 else None
                        if fk0 is not None:
                            usedn = set(self.closure(list(fk0[0]['nodes']) + [self.mrows[ri]['node'] for ri in fk0[0].get('theta', {})])); cur = [j for j in cur if (G_[j] - {0}) & usedn]
                            Y = tuple(sorted(set().union({0}, *[G_[j] for j in cur])))
                            if not cur or self.primal(list(Y), ok, Gt): cur = list(range(len(G_)))
                        size = max(1, len(cur) // 2)          # chunked deletion (few LPs when the core is small)
                        while size >= 1:
                            i = 0
                            while i < len(cur) and len(cur) > 1:
                                trial = cur[:i] + cur[i + size:]
                                if trial and not self.primal(list(tuple(sorted(set().union({0}, *[G_[j] for j in trial])))), ok, Gt): cur = trial
                                else: i += size
                            size //= 2
                        X = tuple(sorted(set().union({0}, *[G_[j] for j in cur])))
                    bad.add(X); handle(X); self.stat['stage%d' % stage] = self.stat.get('stage%d' % stage, 0) + 1
                if found: break
            if verbose and (it % verbose == 0):
                msg = 'it %d cuts %d clauses %d unver %d nlp %d active %d stat %s %.0fs' % (it, len(self.cuts), len(self.cl), self.unverified, self.nlp, sum(act.values()), self.stat, time.time() - t0)
                print(msg, flush=True)
            if not found:
                X = st3[0]; feas, sol = self.primal(list(X), ok, Gt, want=True); assert feas
                self.model = dict(act=[n for n in X], ok=ok, Gt=sorted(Gt), sol=sol, M=M, hact=sorted(self._hact)); return 'FEASIBLE', it

    # ------------------------------------------------------------ export for the independent verifier
    def export(self, path, name='', extra=None):
        J = dict(name=name, S=[list(s) for s in self.S], minagr=self.minagr, hyps=[[[[list(k), v] for k, v in co.items()], ka] for co, ka in self.hyps], ghyps=[[[[list(k), v] for k, v in co.items()], ka] for co, ka in self.ghyps], gcl=[list(p) for p in self.gcl],
                 nodes=[dict(id=n['id'], words=list(n['words']), parents=n['parents'], req=list(n['req']) if n['req'] else None,
                             trig=[n['trig'][0], [int(x) for x in self.T[n['trig'][0]][n['trig'][1]]]] if n['trig'] else None, new=n['new']) for n in self.nodes], cuts=[])
        J['mrows'] = [dict(node=r['node'], tco=[[[int(x) for x in self.T[r['node']][i]], int(r['tv'][i])] for i in np.nonzero(r['tv'])[0]], dco=[[list(self.S[i]), int(r['dv'][i])] for i in np.nonzero(r['dv'])[0]]) for r in self.mrows]
        J['auts'] = [dict(pi=list(h['pi']), sw=h['sw'], wm=[h['wm'][w] for w in range(self.nw)], nm=[h['nm'][n] for n in range(len(self.nodes))], hm=h['hm'], rm=h['rm']) for h in self.auts()[1:]] if any(sy for _, sy in self.cuts) else []
        for rec, sy in self.cuts:
            c = dict(sym=sy, beta=rec['beta'], gamma=rec['gamma'], zeta=[[list(self.S[i]), v] for i, v in rec['zeta'].items()], eta=[[h, v] for h, v in rec['eta'].items()], theta=[[ri, v] for ri, v in rec.get('theta', {}).items()], nodes=[])
            for n, e in rec['nodes'].items():
                c['nodes'].append(dict(id=n, alpha=[[P, [[[int(x) for x in self.T[P][i]], v] for i, v in a.items()]] for P, a in e['alpha'].items()],
                                       y=[[w, y] for w, y in e['y'].items()], z=e['z'], w=[[list(p), v] for p, v in e['w'].items()]))
            J['cuts'].append(c)
        if extra: J.update(extra)
        json.dump(J, open(path, 'w')); return path


def star_S(leaves=(1, 2, 3, 4, 5), centre=False, a=0):
    S = {(c, c) for c in C if c != a} | {(a, l) for l in leaves} | {(l, a) for l in leaves}
    if centre: S.add((a, a))
    return S


def parse_S(s):
    """'1..1../.11.../...' rows of u-colour."""
    return {(a, b) for a, r in enumerate(s.split('/')) for b, ch in enumerate(r) if ch == '1'}
