#!/usr/bin/env python3
"""cq3.py (L-QC, round 2): UNIVERSAL depth-2 instance, design RGL = RG (row groups, cq2.py) + L2g (conditional words).
Soundness: CPROOF.md section 10.

Design RG (cq2.py, CPROOF 9) plus, for every diagonal label p = (a,a,c) and every colour g not in {a,c} and every colour c3 not
in {g,a,c}, a CONDITIONAL word  q = q(a,c;g;c3):  "if some row has u = v = p = g, then q is a word of the family with q = c3 on one
such row".  360 conditional words.  Each brings
  a conditional LABEL node (u,v,q)   (216 types; same Boolean structure as a label of cq.py; requirement type (g,g,c3)),
  a conditional JOIN node (u,v,p,q)  (1296 types; same Boolean structure as a join of cq2.py; requirement type (g,g,g,c3)),
both existing when the TRIGGER holds:  s(a,a)  and  A_p(g,g,g)  (the Boolean of "mu_p(g,g,g) > 0").
Numbering (shared with the verifier, no code shared):
  labels  0..149 as in cq.py;  conditional label 150+i (i = index in CONDS): base = 130717 + 330 i;
  joins   0..59 as in cq2.py;  conditional join 60+i: base = 249517 + 1353 i;   last variable 736596.
A cut may use any labels and joins; a node that is used contributes the negations of its trigger literals to the clause.
"""
import itertools, time, math, sys, os, pickle
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
import scipy.sparse as sp
from pysat.solvers import Cadical153
import cq, cq2
from cq import C, WORDS, WIDX, TX, TY, TZ, TCELL, CU, CV, MASKS, PERM6, DIAG, sv, show
from cq2 import JOINS, JIDX, T4, X4, Y4, Z1, Z2, T41, T42, CELL4, CW, PROJ

NW0 = 150; NJ0 = 60
# key set of the conditional words (env KEYS; CPROOF 10.7):  L2g (default, design RGL): g outside {a,c}, c3 outside {g,a,c} (360 keys);
#   S: g = c, the colour p itself uses, every c3 != g (150 keys);  SP: S plus g outside {a,c} with every c3 != g (750 keys)
KEYS = os.environ.get('KEYS', 'L2g'); assert KEYS in ('L2g', 'S', 'SP')
_ALL = [(a, c, g, c3) for a in C for c in C if c != a for g in C if g != a for c3 in C if c3 != g]
CONDS = [k for k in _ALL if (k[2] not in (k[0], k[1]) and k[3] not in k[:2]) if KEYS == 'L2g'] if KEYS == 'L2g' else [k for k in _ALL if k[2] == k[1] or KEYS == 'SP']
CIDX = {k: i for i, k in enumerate(CONDS)}; NC = len(CONDS); assert NC == {'L2g': 360, 'S': 150, 'SP': 750}[KEYS]
NL = NW0 + NC; NJ = NJ0 + NC
CB0 = cq2.NV2 + 1; DB0 = CB0 + 330 * NC; NV3 = DB0 + 1353 * NC - 1; assert KEYS != 'L2g' or (CB0, DB0, NV3) == (130717, 249517, 736596)
LBASE = np.array([37 + 330 * m for m in range(NW0)] + [CB0 + 330 * i for i in range(NC)], dtype=np.int64)
JBASE = np.array([cq2.JB0 + 1353 * j for j in range(NJ0)] + [DB0 + 1353 * i for i in range(NC)], dtype=np.int64)
CPAR = [WIDX[(a, a, c)] for a, c, g, c3 in CONDS]
LCELL = np.array(list(cq.WCELL) + [7 * g for a, c, g, c3 in CONDS], dtype=np.int64)
LREQ = np.array(list(cq.REQ) + [36 * g + 6 * g + c3 for a, c, g, c3 in CONDS], dtype=np.int64)
CTRIG = [(1 + 7 * a, int(LBASE[CPAR[i]]) + 114 + 43 * g) for i, (a, c, g, c3) in enumerate(CONDS)]      # s(a,a), A_p(g,g,g)
LTRIG = [(1 + int(LCELL[m]),) for m in range(NW0)] + CTRIG
JPAR = np.array([list(x) for x in cq2.JM] + [[CPAR[i], NW0 + i] for i in range(NC)], dtype=np.int64)
JREQ4 = np.array(list(cq2.REQ4) + [216 * g + 36 * g + 6 * g + c3 for a, c, g, c3 in CONDS], dtype=np.int64)
JTRIG = [(1 + 7 * a,) for a, c1, c2 in JOINS] + CTRIG
SELL = NV3 + 1; SELJ = SELL + NL
TRIGT = {}
for _i, (_a, _c, _g, _c3) in enumerate(CONDS): TRIGT.setdefault(CPAR[_i], set()).add(43 * _g)


def Avar(m, t): return int(LBASE[m]) + 114 + t
def Bvar(j, t): return int(JBASE[j]) + 57 + t


def label_clauses(m):
    o = int(LBASE[m]); ntr = [-l for l in LTRIG[m]]; cl = []
    for (p, q, r, d, e, f) in PERM6: cl.append([-(o + 6 * p + f), -sv(q, r), -(o + 36 + 6 * d + e)])
    for side in (0, 1):
        sel = [o + 74 + 20 * side + k for k in range(20)]
        cl.append([o + 72 + side] + sel + ntr)
        for k, M in enumerate(MASKS):
            for x in C:
                for z in C:
                    if (x, z) not in M: cl.append([-sel[k], -(o + 36 * side + 6 * x + z)])
    for t in range(216):
        x, y, z = t // 36, (t // 6) % 6, t % 6
        cl.append([-(o + 114 + t), o + 6 * x + z]); cl.append([-(o + 114 + t), o + 36 + 6 * y + z]); cl.append([-(o + 114 + t), sv(x, y)])
    cl.append([o + 114 + int(LREQ[m])] + ntr)
    return cl


def join_clauses(j):
    m1, m2 = int(JPAR[j, 0]), int(JPAR[j, 1]); jb = int(JBASE[j]); ntr = [-l for l in JTRIG[j]]; cl = []
    for side in (0, 1):                      # rainbow hexagon on (u, w1, w2) and on (v, w1, w2)
        o1 = int(LBASE[m1]) + 36 * side; o2 = int(LBASE[m2]) + 36 * side
        for (p, q, r, d, e, f) in PERM6: cl.append([-(o2 + 6 * p + f), -(o1 + 6 * q + r), -(jb + 6 * d + e)])
    sel = [jb + 37 + k for k in range(20)]
    cl.append([jb + 36] + sel + ntr)
    for k, M in enumerate(MASKS):
        for x in C:
            for z in C:
                if (x, z) not in M: cl.append([-sel[k], -(jb + 6 * x + z)])
    for t in range(1296):
        B = jb + 57 + t
        cl.append([-B, Avar(m1, int(T41[t]))]); cl.append([-B, Avar(m2, int(T42[t]))]); cl.append([-B, jb + 6 * int(Z1[t]) + int(Z2[t])])
    cl.append([jb + 57 + int(JREQ4[j])] + ntr)
    for t in range(216):
        x, y, z = t // 36, (t // 6) % 6, t % 6
        cl.append([-Avar(m1, t)] + ntr + [jb + 57 + 216 * x + 36 * y + 6 * z + z2 for z2 in C])
        cl.append([-Avar(m2, t)] + ntr + [jb + 57 + 216 * x + 36 * y + 6 * z1 + z for z1 in C])
    return cl


class Group3(cq2.Group2):
    def __init__(self):
        super().__init__(); n = len(self.el)
        self.lm = np.zeros((n, NL), dtype=np.int64); self.lm[:, :NW0] = self.wm
        self.jm3 = np.zeros((n, NJ), dtype=np.int64); self.jm3[:, :NJ0] = self.jm
        self.jf3 = np.zeros((n, NJ), dtype=bool); self.jf3[:, :NJ0] = self.jflip
        for g, (pi, sw) in enumerate(self.el):
            for i, (a, c, gg, c3) in enumerate(CONDS):
                i2 = CIDX[(pi[a], pi[c], pi[gg], pi[c3])]; self.lm[g, NW0 + i] = NW0 + i2; self.jm3[g, NJ0 + i] = NJ0 + i2
        self.loff = np.array([self.perm[g][37:37 + 330].astype(np.int64) - (37 + 330 * int(self.wm[g, 0])) for g in range(n)])
        assert self.loff.min() >= 0 and self.loff.max() < 330

    def img_lits(self, g, lits):
        lits = np.asarray(lits, dtype=np.int64); av = np.abs(lits); out = np.zeros(len(lits), dtype=np.int64)
        c = av <= 36; out[c] = 1 + self.cm[g][av[c] - 1]
        L1 = (av >= 37) & (av <= cq.NV); L2 = (av >= CB0) & (av < DB0); L = L1 | L2
        if L.any():
            v = av[L]; one = v <= cq.NV
            m = np.where(one, (v - 37) // 330, NW0 + (v - CB0) // 330); off = np.where(one, (v - 37) % 330, (v - CB0) % 330)
            out[L] = LBASE[self.lm[g][m]] + self.loff[g][off]
        Jm = ((av >= cq2.JB0) & (av < CB0)) | (av >= DB0)
        if Jm.any():
            v = av[Jm]; one = v < CB0
            j = np.where(one, (v - cq2.JB0) // 1353, NJ0 + (v - DB0) // 1353); off = np.where(one, (v - cq2.JB0) % 1353, (v - DB0) % 1353)
            assert np.all((off == 36) | (off >= 57))
            j2 = self.jm3[g][j]; fl = self.jf3[g][j]; t = np.maximum(off - 57, 0)
            p = self.pis[g]; x, y, z1, z2 = p[X4[t]], p[Y4[t]], p[Z1[t]], p[Z2[t]]
            if self.sws[g]: x, y = y, x
            z1, z2 = np.where(fl, z2, z1), np.where(fl, z1, z2)
            out[Jm] = np.where(off == 36, JBASE[j2] + 36, JBASE[j2] + 57 + 216 * x + 36 * y + 6 * z1 + z2)
        assert np.all(out > 0)
        return np.sign(lits) * out


def parents_of(joins): return sorted({int(m) for j in joins for m in JPAR[j]})


def cut_eval(rec):
    """exact integer evaluation (CPROOF 10.2).  Returns (A [(m,t)], B [(j,t4)], pos cells, neg cells, guards [(m,side)], join
    guards [j], trigger variables that are not cells) or None if a side condition fails or the clause is a tautology."""
    beta, gamma, zeta = rec['beta'], rec['gamma'], rec['zeta']; joins = rec.get('joins', {})
    if any(v < 0 for v in zeta.values()): return None
    clam = sum(beta) + sum(gamma); Z = sum(zeta.values())
    g0 = [beta[s // 6] + gamma[s % 6] + zeta.get(s, 0) for s in range(36)]
    A = []; B = []; guards = []; jg = []; trig = set(); neg = {s for s, v in zeta.items() if v > 0}
    sub = {}
    for j, e in joins.items():
        if e['z'] < 0 or e['w'] < 0: return None
        Z += e['z']; trig |= set(JTRIG[j])
        a1 = np.array(e['a1'], dtype=object); a2 = np.array(e['a2'], dtype=object)
        for m, a in ((int(JPAR[j, 0]), a1), (int(JPAR[j, 1]), a2)): sub[m] = sub.get(m, 0) + a
        g = a1[T41] + a2[T42] + e['w'] * CW.astype(object); g[JREQ4[j]] += e['z']
        B += [(j, int(t)) for t in np.nonzero(g > 0)[0]]
        if e['w'] > 0: jg.append(j)
    for m in sorted(set(rec['nodes']) | set(sub)):
        e = rec['nodes'].get(m); g = np.zeros(216, dtype=object); trig |= set(LTRIG[m])
        if e is not None:
            al, y, z, wu, wv = e['alpha'], e['y'], e['z'], e['wu'], e['wv']
            if z < 0 or wu < 0 or wv < 0: return None
            clam += sum(y); Z += z
            for s in range(36): g0[s] -= al[s]
            g = np.array(al, dtype=object)[TCELL] + np.array(y, dtype=object)[TZ] + wu * CU.astype(object) + wv * CV.astype(object)
            g[LREQ[m]] += z
            if wu > 0: guards.append((m, 0))
            if wv > 0: guards.append((m, 1))
        if m in sub: g = g - sub[m]
        A += [(m, int(t)) for t in np.nonzero(g > 0)[0]]
    if clam < 0 or (Z <= 0 and clam <= 0): return None
    neg |= {l - 1 for l in trig if l <= 36}; tneg = sorted(l for l in trig if l > 36)
    pos = {s for s in range(36) if g0[s] > 0}
    if pos & neg: return None
    if set(tneg) & {Avar(m, t) for m, t in A}: return None
    return A, B, sorted(pos), sorted(neg), guards, jg, tneg


def clause_of(ev):
    A, B, pos, neg, guards, jg, tneg = ev
    return sorted([Avar(m, t) for m, t in A] + [Bvar(j, t) for j, t in B] + [1 + s for s in pos] + [-(1 + s) for s in neg]
                  + [-(int(LBASE[m]) + 72 + side) for m, side in guards] + [-(int(JBASE[j]) + 36) for j in jg] + [-v for v in tneg])


def node_name(m): return list(WORDS[m]) if m < NW0 else ['c'] + list(CONDS[m - NW0])
def join_name(j): return list(JOINS[j]) if j < NJ0 else ['c'] + list(CONDS[j - NJ0])


class Engine:
    def __init__(self, G=None, verbose=0, fine=True, boost=0, joins=True, conds=True):
        self.G = G or Group3(); self.fine = fine; self.pr = {}; self.prj = {}; self.spent = set(); self.boost = boost; self.deep = os.environ.get('DEEP', '1') == '1'
        self.use_joins = joins and os.environ.get('JOINS', '1') == '1'; self.use_conds = conds and os.environ.get('CONDS', '1') == '1'; self.cut_by = {}
        self.nl = NL if self.use_conds else NW0; self.nj = NJ if self.use_conds else NJ0
        self.solver = Cadical153()
        for m in range(self.nl):
            for c in label_clauses(m): self.solver.add_clause(c + [-(SELL + m)])
        for j in range(self.nj):
            for c in join_clauses(j): self.solver.add_clause(c + [-(SELJ + j)])
        self.selall = [SELL + m for m in range(self.nl)] + [SELJ + j for j in range(self.nj)]
        self.solver.set_phases([int(LBASE[m]) + i for m in range(self.nl) for i in range(72)] + [int(JBASE[j]) + i for j in range(self.nj) for i in range(36)])
        self.recs = []; self.lits = []; self.PM = []; self.NM = []; self.nodes_of = []
        self.keys = set(); self.log = []; self.added = []
        self.nlp = 0; self.nfail = 0; self.stat = {}
        self.static(); self.nstatic = len(self.recs)

    # ------------------------------------------------------------ cut pool
    def static(self):
        for m in range(self.nl):
            for s in range(36):
                al = [0] * 36; al[s] = 1
                self.new_cut(dict(beta=[0] * 6, gamma=[0] * 6, zeta={s: 1}, nodes={m: dict(alpha=al, y=[0] * 6, z=0, wu=0, wv=0)}, joins={}), None, images=False)
            for c in C:
                self.new_cut(dict(beta=[0] * 6, gamma=[0] * 6, zeta={}, nodes={m: dict(alpha=[0] * 36, y=[int(x == c) for x in C], z=0, wu=0, wv=0)}, joins={}), None, images=False)

    def _register(self, rec):
        ev = cut_eval(rec); assert ev is not None; cl = clause_of(ev)
        self.recs.append(rec); self.lits.append(np.array(cl, dtype=np.int64))
        self.PM.append(sum(1 << s for s in ev[2])); self.NM.append(sum(1 << s for s in ev[3])); self.added.append(set())
        self.nodes_of.append((sorted(set(rec['nodes']) | set(parents_of(rec.get('joins', {})))), sorted(rec.get('joins', {}))))
        return ev, cl

    def new_cut(self, rec, S, images=True):
        k = len(self.recs); ev, cl = self._register(rec)
        n = self._put(k, 0, tuple(cl))
        if S is not None: self.spent |= set(ev[2]) | set(ev[3])
        if images and S is not None: self.cand_extend(S, [k])
        return n

    def _put(self, k, g, key):
        self.added[k].add(g)
        if key in self.keys: return 0
        labs = tuple(sorted(int(self.G.lm[g, m]) for m in self.nodes_of[k][0])); jns = tuple(sorted(int(self.G.jm3[g, j]) for j in self.nodes_of[k][1]))
        self.keys.add(key); self.solver.add_clause(list(key) + [-(SELL + m) for m in labs] + [-(SELJ + j) for j in jns]); self.log.append((k, g))
        self.cut_by.setdefault((labs, jns), []).append(list(key)); return 1

    # ------------------------------------------------------------ lazy symmetric images
    def cand_reset(self, S):
        self.cand = []; self._inv_imgs = self.G.all_images(S)[self.G.inv]
        self.cand_extend(S, range(self.nstatic, len(self.recs)))

    def cand_extend(self, S, ks):
        ks = list(ks)
        if not ks: return
        PMa = np.array([self.PM[k] for k in ks], dtype=np.uint64); NMa = np.array([self.NM[k] for k in ks], dtype=np.uint64); T = self._inv_imgs
        rel = ((PMa[None, :] & T[:, None]) == 0) & ((NMa[None, :] & ~T[:, None]) == 0)
        for g, i in zip(*np.nonzero(rel)):
            k = ks[i]; g = int(g)
            if g in self.added[k]: continue
            self.cand.append((k, g, self.G.img_lits(g, self.lits[k])))

    def cand_scan(self, mv):
        n = 0; keep = []
        for k, g, L in self.cand:
            if g in self.added[k]: continue
            if not np.any(mv[np.abs(L)] == (L > 0)): n += self._put(k, g, tuple(sorted(int(x) for x in L)))
            else: keep.append((k, g, L))
        self.cand = keep; return n

    # ------------------------------------------------------------ model -> LP data
    def state(self, S, mv):
        Sb = np.array([(S >> i) & 1 for i in range(36)], dtype=bool); act = [m for m in range(self.nl) if all(mv[l] for l in LTRIG[m])]
        ok = {}; gu = {}; gv = {}; self.pr = {}; self.prj = {}; okj = {}; gj = {}
        for m in act:
            o = int(LBASE[m]); P = mv[o:o + 36]; R = mv[o + 36:o + 72]
            pr = P[6 * TX + TZ] & R[6 * TY + TZ]; self.pr[m] = pr
            # a trigger type (g,g,g) of a first word whose Boolean A_p(g,g,g) is FALSE in the model must carry no mass: otherwise the LP
            # could use rows with u = v = p = g while the conditional words of that trigger are absent (false FEASIBLE verdicts;
            # found by the check "FEASIBLE under S and inside a certified S cube", 28 Nov 2026).  Cuts are not affected (they are verified).
            for t in TRIGT.get(m, ()):
                if pr[t] and not mv[o + 114 + t]: pr[t] = False
            ok[m] = Sb[TCELL] & pr; gu[m] = bool(mv[o + 72]); gv[m] = bool(mv[o + 73])
        jact = [j for j in range(self.nj) if all(mv[l] for l in JTRIG[j]) and (self.use_joins or j >= NJ0)]
        for j in jact:
            jb = int(JBASE[j]); Q = mv[jb:jb + 36]; m1, m2 = JPAR[j]
            pj = self.pr[m1][T41] & self.pr[m2][T42] & Q[6 * Z1 + Z2]; self.prj[j] = pj
            okj[j] = Sb[CELL4] & pj; gj[j] = bool(mv[jb + 36])
        self.st = dict(Sb=Sb, ok=ok, gu=gu, gv=gv, okj=okj, gj=gj)
        return Sb, act, jact

    def primal(self, XL, XJ=(), want=False):
        """joint LP over the root, the labels XL and the joins XJ (their two labels must be in XL)."""
        self.nlp += 1; st = self.st; Sb, ok, gu, gv, okj, gj = st['Sb'], st['ok'], st['gu'], st['gv'], st['okj'], st['gj']
        Sc = np.nonzero(Sb)[0]; nS = len(Sc); cpos = np.full(36, -1, dtype=np.int64); cpos[Sc] = np.arange(nS)
        er = [Sc // 6, 6 + Sc % 6]; ec = [1 + np.arange(nS), 1 + np.arange(nS)]; ev = [np.ones(nS), np.ones(nS)]; eb = [1.0] * 12; nr = 12
        ur = [np.arange(nS), np.arange(nS)]; uc = [np.zeros(nS, dtype=np.int64), 1 + np.arange(nS)]; uv = [np.ones(nS), -np.ones(nS)]; nu = nS
        col = 1 + nS; cols = {}; erow = {}; urow = {}; self._dual = None
        for m in XL:
            idx = np.nonzero(ok[m])[0]; k = len(idx); c0 = col; col += k; cols[m] = (c0, idx); cc = c0 + np.arange(k)
            if len(np.unique(idx % 6)) < 6: self._dual = ([m], []); return (False, None) if want else False
            e0 = nr; u0 = nu
            er.append(nr + cpos[idx // 6]); ec.append(cc); ev.append(np.ones(k))
            er.append(nr + np.arange(nS)); ec.append(1 + np.arange(nS)); ev.append(-np.ones(nS)); eb += [0.0] * nS; nr += nS
            er.append(nr + idx % 6); ec.append(cc); ev.append(np.ones(k)); eb += [1.0] * 6; nr += 6
            rq = int(LREQ[m]); ur.append([nu]); uc.append([0]); uv.append([1.0])
            if ok[m][rq]: ur.append([nu]); uc.append([c0 + int(np.searchsorted(idx, rq))]); uv.append([-1.0])
            nu += 1
            for flag, cf in ((gu[m], CU), (gv[m], CV)):
                if flag:
                    c = cf[idx]; nz = np.nonzero(c)[0]
                    ur.append(np.full(len(nz), nu)); uc.append(cc[nz]); uv.append(-c[nz].astype(float)); nu += 1
            erow[('L', m)] = (e0, nr); urow[('L', m)] = (u0, nu)
        jcols = {}
        for j in XJ:
            idx = np.nonzero(okj[j])[0]; k = len(idx); c0 = col; col += k; jcols[j] = (c0, idx); cc = c0 + np.arange(k); e0 = nr; u0 = nu
            for p in (0, 1):
                m = int(JPAR[j, p]); cm, im = cols[m]; pos = np.searchsorted(im, PROJ[p][idx])
                er.append(nr + pos); ec.append(cc); ev.append(np.ones(k))
                er.append(nr + np.arange(len(im))); ec.append(cm + np.arange(len(im))); ev.append(-np.ones(len(im))); eb += [0.0] * len(im); nr += len(im)
            rq = int(JREQ4[j]); ur.append([nu]); uc.append([0]); uv.append([1.0])
            if okj[j][rq]: ur.append([nu]); uc.append([c0 + int(np.searchsorted(idx, rq))]); uv.append([-1.0])
            nu += 1
            if gj[j]:
                c = CW[idx]; nz = np.nonzero(c)[0]
                ur.append(np.full(len(nz), nu)); uc.append(cc[nz]); uv.append(-c[nz].astype(float)); nu += 1
            erow[('J', j)] = (e0, nr); urow[('J', j)] = (u0, nu)
        Aeq = sp.csr_matrix((np.concatenate(ev), (np.concatenate(er), np.concatenate(ec))), shape=(nr, col))
        Aub = sp.csr_matrix((np.concatenate([np.asarray(x, dtype=float) for x in uv]), (np.concatenate([np.asarray(x, dtype=np.int64) for x in ur]), np.concatenate([np.asarray(x, dtype=np.int64) for x in uc]))), shape=(nu, col))
        cost = np.zeros(col); cost[0] = -1
        res = linprog(cost, A_ub=Aub, b_ub=np.zeros(nu), A_eq=Aeq, b_eq=np.array(eb), bounds=[(0, 1)] + [(0, None)] * (col - 1), method='highs')
        if res.status == 2: return (False, None) if want else False
        assert res.status == 0, res.message
        feas = res.x[0] > 1e-7
        if feas and res.x[0] < 1e-5: self.stat['marginal'] = self.stat.get('marginal', 0) + 1
        if not feas and len(XL) + len(XJ) > 3:
            try:
                de = np.abs(res.eqlin.marginals); du = np.abs(res.ineqlin.marginals)
                hit = lambda key: (erow[key][1] > erow[key][0] and de[erow[key][0]:erow[key][1]].max() > 1e-9) or (urow[key][1] > urow[key][0] and du[urow[key][0]:urow[key][1]].max() > 1e-9)
                self._dual = ([m for m in XL if hit(('L', m))], [j for j in XJ if hit(('J', j))])
            except Exception: self._dual = None
        if not want: return feas
        if not feas: return False, None
        sol = dict(eps=float(res.x[0]), D={int(s): float(res.x[1 + i]) for i, s in enumerate(Sc)}, mu={m: {int(t): float(res.x[c0 + i]) for i, t in enumerate(idx) if res.x[c0 + i] > 1e-10} for m, (c0, idx) in cols.items()},
                   nu={j: {int(t): float(res.x[c0 + i]) for i, t in enumerate(idx) if res.x[c0 + i] > 1e-10} for j, (c0, idx) in jcols.items()})
        return True, sol

    # ------------------------------------------------------------ Farkas LP -> exact universal cut
    def farkas(self, XL, XJ=(), univ=True, scale=1.0, pen=1e-3, pen2=2e-2, method='highs-ds'):
        st = self.st; Sb, ok, gu, gv, okj, gj = st['Sb'], st['ok'], st['gu'], st['gv'], st['okj'], st['gj']
        Sc = np.nonzero(Sb)[0]; nS = len(Sc); Ac = np.nonzero(~Sb)[0] if univ else np.zeros(0, dtype=np.int64); nA = len(Ac)
        apos = np.full(36, -1, dtype=np.int64); apos[Ac] = np.arange(nA)
        sp_ = self.spent if self.boost else None
        lo = [-8.0 * scale] * 12 + [0.0] * (nS + nA); hi = [8.0 * scale] * 12 + [1.0] * nS + [None] * nA
        cost = [0.0] * 12 + [1e-4 * (1.0 if (sp_ is None or s in sp_) else self.boost) for s in Sc] + [pen2 * (1.0 if (sp_ is None or s in sp_) else self.boost) for s in Ac]
        oz0 = 12; ot = 12 + nS; col = 12 + nS + nA
        R, Cc, V = [], [], []
        def put(r, c, v): R.append(np.asarray(r, dtype=np.int64)); Cc.append(np.asarray(c, dtype=np.int64)); V.append(np.asarray(v, dtype=float))
        ar36 = np.arange(36)
        put(ar36, ar36 // 6, np.ones(36)); put(ar36, 6 + ar36 % 6, np.ones(36)); put(Sc, oz0 + np.arange(nS), np.ones(nS))
        if nA: put(Ac, ot + np.arange(nA), -np.ones(nA))
        nr = 36; off = {}; rmaps = {}; tS = Sb[TCELL]
        for m in XL:
            oa = col; oy = col + 36; oz = col + 42; ou = col + 43; ov = col + 44; col += 45
            lo += [-4.0 * scale] * 36 + [-1.0 * scale] * 6 + [0.0, 0.0, 0.0]; hi += [4.0 * scale] * 36 + [1.0 * scale] * 6 + [1.0, 4.0 * scale if gu[m] else 0.0, 4.0 * scale if gv[m] else 0.0]
            cost += [0.0] * 42 + [0.0, 1e-5, 1e-5]
            nal = np.nonzero((tS & ~ok[m]) | (~tS & ~self.pr[m]))[0] if (univ and self.fine) else np.nonzero(tS & ~ok[m])[0]
            osl = col; col += len(nal); lo += [0.0] * len(nal); hi += [None] * len(nal); cost += [pen] * len(nal)
            off[m] = (oa, oy, oz, ou, ov)
            rows = (np.arange(216) if univ else np.nonzero(tS)[0]); rmap = np.full(216, -1, dtype=np.int64); rmap[rows] = nr + np.arange(len(rows)); rmaps[m] = (rmap, rows)
            put(rmap[rows], oa + TCELL[rows], np.ones(len(rows))); put(rmap[rows], oy + TZ[rows], np.ones(len(rows)))
            put(ar36, oa + ar36, -np.ones(36))
            put([rmap[LREQ[m]]], [oz], [1.0])
            nz = rows[CU[rows] != 0]; put(rmap[nz], np.full(len(nz), ou), CU[nz]); nz = rows[CV[rows] != 0]; put(rmap[nz], np.full(len(nz), ov), CV[nz])
            put(rmap[nal], osl + np.arange(len(nal)), -np.ones(len(nal)))
            if nA:
                ta = rows[~tS[rows] & (self.pr[m][rows] if self.fine else True)]; put(rmap[ta], ot + apos[TCELL[ta]], -np.ones(len(ta)))
            nr += len(rows)
        joff = {}; t4S = Sb[CELL4]
        for j in XJ:
            o1 = col; o2 = col + 216; oz = col + 432; ow = col + 433; col += 434
            lo += [-4.0 * scale] * 432 + [0.0, 0.0]; hi += [4.0 * scale] * 432 + [1.0, 4.0 * scale if gj[j] else 0.0]; cost += [0.0] * 432 + [0.0, 1e-5]
            joff[j] = (o1, o2, oz, ow)
            rows = (T4 if univ else np.nonzero(t4S)[0]); rmap = np.full(1296, -1, dtype=np.int64); rmap[rows] = nr + np.arange(len(rows))
            put(rmap[rows], o1 + T41[rows], np.ones(len(rows))); put(rmap[rows], o2 + T42[rows], np.ones(len(rows)))
            put([rmap[JREQ4[j]]], [oz], [1.0])
            nz = rows[CW[rows] != 0]; put(rmap[nz], np.full(len(nz), ow), CW[nz])
            nal = np.nonzero((t4S & ~okj[j]) | (~t4S & ~self.prj[j]))[0] if (univ and self.fine) else np.nonzero(t4S & ~okj[j])[0]
            osl = col; col += len(nal); lo += [0.0] * len(nal); hi += [None] * len(nal); cost += [pen] * len(nal)
            put(rmap[nal], osl + np.arange(len(nal)), -np.ones(len(nal)))
            if nA:
                ta = rows[~t4S[rows] & (self.prj[j][rows] if self.fine else True)]; put(rmap[ta], ot + apos[CELL4[ta]], -np.ones(len(ta)))
            for p, o in ((0, o1), (1, o2)):                       # the marginal multipliers are subtracted on the label
                rm, rws = rmaps[int(JPAR[j, p])]; put(rm[rws], o + rws, -np.ones(len(rws)))
            nr += len(rows)
        clc = list(range(12)) + [off[m][1] + c for m in XL for c in C]
        put(np.full(len(clc), nr), clc, -np.ones(len(clc))); nr += 1
        Aub = sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(Cc))), shape=(nr, col))
        zc = list(range(oz0, oz0 + nS)) + [off[m][2] for m in XL] + [joff[j][2] for j in XJ]
        Aeq = sp.csr_matrix((np.ones(len(zc)), (np.zeros(len(zc), dtype=np.int64), zc)), shape=(1, col))
        res = linprog(np.array(cost), A_ub=Aub, b_ub=np.zeros(nr), A_eq=Aeq, b_eq=[1.0], bounds=list(zip(lo, hi)), method=method)
        if res.status != 0: self.stat['f_lpfail'] = self.stat.get('f_lpfail', 0) + 1; return None
        x = res.x
        # fast path: a common denominator L for all multipliers (tested on the whole solution vector with numpy); the
        # per-value rounding with Fractions is only used when no such L exists
        dens = None
        for Lc in (12, 60, 840, 27720, 720720):
            yv = x * Lc
            if np.abs(yv - np.rint(yv)).max() <= 1e-6: dens = [Lc]; xi = np.rint(yv); break
        for den in (dens or (12, 60, 840, 27720, 10 ** 4, 10 ** 6, 10 ** 8)):
            f = (lambda v: Fr(int(round(float(v) * den)), den)) if dens else (lambda v: Fr(float(v)).limit_denominator(den))
            vals = [f(x[i]) for i in range(12)] + [max(Fr(0), f(x[oz0 + i])) for i in range(nS)]
            nv_ = {}; jv_ = {}
            for m in XL:
                oa, oy, oz, ou, ov = off[m]
                nv_[m] = [f(x[oa + i]) for i in range(42)] + [max(Fr(0), f(x[oz])), max(Fr(0), f(x[ou])), max(Fr(0), f(x[ov]))]
            for j in XJ:
                o1, o2, oz, ow = joff[j]
                jv_[j] = [f(x[o1 + i]) for i in range(432)] + [max(Fr(0), f(x[oz])), max(Fr(0), f(x[ow]))]
            L = 1
            for v in vals + [w for l in nv_.values() for w in l] + [w for l in jv_.values() for w in l]:
                if v != 0: L = L * v.denominator // math.gcd(L, v.denominator)
            I = lambda v: int(v * L)
            rec = dict(beta=[I(v) for v in vals[:6]], gamma=[I(v) for v in vals[6:12]], zeta={int(Sc[i]): I(vals[12 + i]) for i in range(nS) if vals[12 + i] != 0}, nodes={}, joins={})
            for j in XJ:
                l = jv_[j]; e = dict(a1=[I(v) for v in l[:216]], a2=[I(v) for v in l[216:432]], z=I(l[432]), w=I(l[433]))
                if any(e['a1'][t] or e['a2'][t] for t in np.nonzero(tS)[0]) or e['z'] or e['w']: rec['joins'][j] = e
            par = set(parents_of(rec['joins']))
            for m in XL:
                l = nv_[m]; e = dict(alpha=[I(v) for v in l[:36]], y=[I(v) for v in l[36:42]], z=I(l[42]), wu=I(l[43]), wv=I(l[44]))
                if m in par or any(e['alpha'][s] for s in Sc) or any(e['y']) or e['z'] or e['wu'] or e['wv']: rec['nodes'][m] = e
            if not rec['nodes']: continue
            self.fix_absent(rec, Sb)
            ev = cut_eval(rec)
            if ev is None: self.stat['f_eval'] = self.stat.get('f_eval', 0) + 1; continue
            A, B, pos, neg, guards, jg, tneg = ev
            if any(Sb[s] for s in pos) or any(not Sb[s] for s in neg): self.stat['f_cells'] = self.stat.get('f_cells', 0) + 1; continue
            if any(self.pr[m][t] for m, t in A) or any(self.prj[j][t] for j, t in B): self.stat['f_sat'] = self.stat.get('f_sat', 0) + 1; continue
            self.stat['f_ok_den%d' % den] = self.stat.get('f_ok_den%d' % den, 0) + 1; return rec
        return None

    def fix_absent(self, rec, Sb):
        """exact choice of the LABEL multipliers alpha_m(s) on the cells outside the current support (as in cq2.py)."""
        nodes = rec['nodes']; pr = self.pr if self.fine else None; sub = {}
        for j, e in rec['joins'].items():
            for m, a in ((int(JPAR[j, 0]), e['a1']), (int(JPAR[j, 1]), e['a2'])):
                sub[m] = [p + q for p, q in zip(sub[m], a)] if m in sub else list(a)
        def part(m, x, y, c):
            e = nodes[m]; return e['y'][c] + e['wu'] * (int(x == c) - int(x == y)) + e['wv'] * (int(y == c) - int(x == y)) - (sub[m][36 * x + 6 * y + c] if m in sub else 0)
        for s in range(36):
            if Sb[s]: continue
            x, y = s // 6, s % 6; done = False
            if pr is not None:
                Mf = {m: [part(m, x, y, c) for c in C if pr[m][6 * s + c]] for m in nodes}
                free = [m for m in nodes if not Mf[m]]; bg = rec['beta'][x] + rec['gamma'][y]
                tot = bg + sum(max(v) for v in Mf.values() if v)
                if free or tot <= 0:
                    for m, e in nodes.items():
                        if Mf[m]: e['alpha'][s] = -max(Mf[m])
                    if free:
                        for m in free: nodes[m]['alpha'][s] = -max(part(m, x, y, c) for c in C)
                        need = bg - sum(e['alpha'][s] for e in nodes.values())
                        if need > 0: nodes[free[0]]['alpha'][s] += need
                    elif tot < 0:
                        m0 = next(iter(nodes)); nodes[m0]['alpha'][s] += tot
                    done = True
            if not done:
                for m, e in nodes.items(): e['alpha'][s] = -max(part(m, x, y, c) for c in C)

    def _farkas_try(self, XL, XJ=()):
        order = (dict(), dict(scale=50.0), dict(method='highs'), dict(pen=1.0, pen2=1.0), dict(scale=7.0, pen=1e-2), dict(scale=1000.0, method='highs'), dict(pen2=0.0), dict(pen2=0.0, scale=50.0), dict(pen2=0.0, method='highs', scale=1000.0))
        if XJ: order = (order[3], order[6], order[4], order[0]) + order[1:3] + (order[5],) + order[7:]      # cuts with joins: the sparse variants succeed far more often (measured)
        for kw in order:
            rec = self.farkas(XL, XJ, **kw); self._kwi = getattr(self, '_kwi', 0)
            if rec is not None: self.stat['kw_' + '_'.join('%s%s' % kv for kv in sorted(kw.items()))] = self.stat.get('kw_' + '_'.join('%s%s' % kv for kv in sorted(kw.items())), 0) + 1; return rec
        return None

    def closure(self, XL, XJ): return sorted(set(XL) | set(parents_of(XJ))), sorted(XJ)

    def shrink(self, XL, XJ):
        """a small infeasible sub-configuration: items are labels and joins; a join always brings its two labels."""
        items = [('L', m) for m in XL] + [('J', j) for j in XJ]
        def infeasible(it): return not self.primal(*self.closure([m for k, m in it if k == 'L'], [j for k, j in it if k == 'J']))
        if self._dual is not None:
            used = [('L', m) for m in self._dual[0]] + [('J', j) for j in self._dual[1]]
            if used and len(used) < len(items) and infeasible(used): items = used
        cur = [x for x in items if x[0] == 'J'] + [x for x in items if x[0] == 'L']; size = max(1, len(cur) // 2)
        while size >= 1:
            i = 0
            while i < len(cur) and len(cur) > 1:
                trial = cur[:i] + cur[i + size:]
                if trial and infeasible(trial): cur = trial
                else: i += size
            size //= 2
        return self.closure([m for k, m in cur if k == 'L'], [j for k, j in cur if k == 'J'])

    # ------------------------------------------------------------ CEGAR on one support
    def kill(self, S, tlimit=60, want_core=True):
        t0 = time.process_time(); w0 = time.time(); assum = [(1 + i) if (S >> i) & 1 else -(1 + i) for i in range(36)] + self.selall
        self.cand_reset(S); it = 0; fcache = set(); rgsol = {}; ncut0 = len(self.recs); nlog0 = len(self.log); self.spent = set()
        info = lambda **kw: dict(it=it, newcuts=len(self.recs) - ncut0, newclauses=len(self.log) - nlog0, sec=round(time.process_time() - t0, 2), wall=round(time.time() - w0, 2), **kw)
        def cut(XL, XJ, kind):
            rec = self._farkas_try(XL, XJ)
            if rec is None: return False
            self.new_cut(rec, S); self.stat[kind] = self.stat.get(kind, 0) + 1; return True
        while True:
            it += 1
            if time.process_time() - t0 > tlimit: return 'UNKNOWN', info()
            if not self.solver.solve(assumptions=assum):
                core = self.solver.get_core() or []
                return 'KILLED', info(core=[l for l in core if abs(l) <= 36], labels=(sorted(l - SELL for l in core if SELL <= l < SELJ), sorted(l - SELJ for l in core if l >= SELJ)))
            mv = np.zeros(NV3 + 1, dtype=bool); mv[1:] = np.array(self.solver.get_model()[:NV3]) > 0
            if self.cand_scan(mv): continue
            Sb, act, jact = self.state(S, mv); st = self.st; found = 0
            lkey = lambda m: (st['ok'][m].tobytes(), st['gu'][m], st['gv'][m])
            jkey = lambda j: (st['okj'][j].tobytes(), st['gj'][j])
            for m in act:                                                     # stage 1: single labels (level 1 and conditional)
                key = ('L', m) + lkey(m)
                if key in fcache: continue
                if self.primal([m]): fcache.add(key); continue
                if not cut([m], [], 'single'): self.nfail += 1; return 'UNKNOWN', info(fail='rounding')
                found += 1
                if time.process_time() - t0 > tlimit: break
            if found: continue
            for j in jact:                                                    # stage 2: one join (row-group or conditional) with its two labels
                m1, m2 = int(JPAR[j, 0]), int(JPAR[j, 1])
                key = ('J', j) + jkey(j) + lkey(m1) + lkey(m2)
                if key in fcache: continue
                if self.primal([m1, m2], [j]): fcache.add(key); continue
                if not cut([m1, m2], [j], 'join' if j < NJ0 else 'chain'): self.nfail += 1; return 'UNKNOWN', info(fail='rounding')
                found += 1
                if time.process_time() - t0 > tlimit: break
            if found: continue
            for a in C:                                                       # stage 3: one row group (five labels, ten joins)
                js = [j for j in jact if j < NJ0 and JOINS[j][0] == a]
                if not js: continue
                XL, XJ = self.closure([], js)
                key = ('G', a) + tuple(x for j in XJ for x in jkey(j)) + tuple(x for m in XL for x in lkey(m))
                if key in fcache: continue
                if self.primal(XL, XJ): fcache.add(key); continue
                XL, XJ = self.shrink(XL, XJ)
                if not cut(XL, XJ, 'group'): self.nfail += 1; return 'UNKNOWN', info(fail='rounding')
                found += 1
            if found: continue
            act1 = [m for m in act if m < NW0]; jact1 = [j for j in jact if j < NJ0]
            key = ('RG',) + tuple(x for j in jact1 for x in jkey(j)) + tuple(x for m in act1 for x in lkey(m))
            feas = key in fcache
            if not feas:                                                      # stage 4: all level-1 labels and row-group joins (design RG)
                feas, sol = self.primal(act1, jact1, want=True)
                if feas: fcache.add(key); rgsol[key] = sol
                else:
                    XL, XJ = self.shrink(act1, jact1)
                    if not cut(XL, XJ, 'joint'):
                        if not cut(act1, jact1, 'joint'): self.nfail += 1; return 'UNKNOWN', info(fail='rounding')
                    continue
            cj = [j for j in jact if j >= NJ0]
            if not cj:
                sol = rgsol[key]
                return 'FEASIBLE', info(sol=sol, ok={m: np.nonzero(st['ok'][m])[0].tolist() for m in act}, gu=[m for m in act if st['gu'][m]], gv=[m for m in act if st['gv'][m]],
                                        okj={j: np.nonzero(st['okj'][j])[0].tolist() for j in jact}, gj=[j for j in jact if st['gj'][j]])
            for p in sorted({int(JPAR[j, 0]) for j in cj}):                   # stage 5: one level-1 word with all its conditional words
                js = [j for j in cj if int(JPAR[j, 0]) == p]; XL, XJ = self.closure([], js)
                key = ('P', p) + tuple(x for j in XJ for x in jkey(j)) + tuple(x for m in XL for x in lkey(m))
                if key in fcache: continue
                if self.primal(XL, XJ): fcache.add(key); continue
                XL, XJ = self.shrink(XL, XJ)
                if not cut(XL, XJ, 'under'): self.nfail += 1; return 'UNKNOWN', info(fail='rounding')
                found += 1
            if found: continue
            if time.process_time() - t0 > tlimit: return 'UNKNOWN', info(fail='cap before the full LP')
            feas, sol = self.primal(act, jact, want=True)                     # stage 6: everything
            if feas: return 'FEASIBLE', info(sol=sol, ok={m: np.nonzero(st['ok'][m])[0].tolist() for m in act}, gu=[m for m in act if st['gu'][m]], gv=[m for m in act if st['gv'][m]],
                                             okj={j: np.nonzero(st['okj'][j])[0].tolist() for j in jact}, gj=[j for j in jact if st['gj'][j]])
            XL, XJ = self.shrink(act, jact)
            if not cut(XL, XJ, 'full'):
                if not cut(act, jact, 'full'): self.nfail += 1; return 'UNKNOWN', info(fail='rounding')
            self.stat['fullsize'] = self.stat.get('fullsize', 0) + len(XL) + len(XJ)

    # ------------------------------------------------------------ cube = shrunk UNSAT core over the 36 support literals
    def shrink_core(self, core, labels=None, order=None):
        core = list(core); mini = None; extra = self.selall
        if labels:
            Ls, Js = labels; L = set(Ls) | set(parents_of(Js)); Jset = set(Js)
            L |= {CPAR[m - NW0] for m in L if m >= NW0}
            cl = [c for m in sorted(L) for c in label_clauses(m)] + [c for j in Js for c in join_clauses(j)] + [c for (labs, jns), lst in self.cut_by.items() if set(labs) <= L and set(jns) <= Jset for c in lst]
            mini = Cadical153(bootstrap_with=cl); extra = []
            if mini.solve(assumptions=core): mini.delete(); mini = None; extra = self.selall
        sol = mini or self.solver
        for lit in (order or sorted(core, key=lambda l: (l > 0, abs(l)))):
            if lit not in core: continue
            trial = [l for l in core if l != lit]
            if not sol.solve(assumptions=trial + extra):
                c2 = set(sol.get_core() or []); core = [l for l in trial if l in c2]
        if mini is not None:
            mini.delete()
            if self.deep:
                for lit in sorted(core, key=lambda l: (l > 0, abs(l))):
                    if lit not in core: continue
                    trial = [l for l in core if l != lit]
                    if not self.solver.solve(assumptions=trial + self.selall):
                        c2 = set(self.solver.get_core() or []); core = [l for l in trial if l in c2]
        pos = sum(1 << (l - 1) for l in core if l > 0); neg = sum(1 << (-l - 1) for l in core if l < 0)
        return pos, neg

    # ------------------------------------------------------------ certificate (DATA only), persistence
    def export(self, path, cubes, nlog=None, name='', expect=True):
        import json
        log = self.log[:nlog] if nlog is not None else self.log
        used = sorted({k for k, g in log}); kid = {k: i for i, k in enumerate(used)}
        J = dict(name=name, design=({'L2g': 'RGL', 'S': 'S', 'SP': 'SP'}[KEYS]) if self.use_conds else 'RG', cuts=[], clauses=[], cubes=[dict(pos=[i for i in range(36) if p >> i & 1], neg=[i for i in range(36) if n >> i & 1]) for p, n in cubes])
        for k in used:
            r = self.recs[k]
            J['cuts'].append(dict(beta=r['beta'], gamma=r['gamma'], zeta=[[int(s), int(v)] for s, v in r['zeta'].items()],
                                  nodes=[dict(m=node_name(m), alpha=[int(x) for x in e['alpha']], y=[int(x) for x in e['y']], z=int(e['z']), wu=int(e['wu']), wv=int(e['wv'])) for m, e in r['nodes'].items()],
                                  joins=[dict(j=join_name(j), a1=[int(x) for x in e['a1']], a2=[int(x) for x in e['a2']], z=int(e['z']), w=int(e['w'])) for j, e in r.get('joins', {}).items()]))
        for k, g in log: pi, sw = self.G.el[g]; J['clauses'].append([kid[k], list(pi), sw])
        if expect: J['expect'] = [sorted(int(x) for x in self.G.img_lits(g, self.lits[k])) for k, g in log]
        json.dump(J, open(path, 'w')); return path

    def dump(self, path):
        pickle.dump(dict(recs=self.recs[self.nstatic:], log=self.log), open(path + '.tmp', 'wb')); os.replace(path + '.tmp', path)

    def load(self, path):
        J = pickle.load(open(path, 'rb')); assert len(self.recs) == self.nstatic == len(self.log) and J['log'][:self.nstatic] == self.log
        for rec in J['recs']: self._register(rec)
        for k, g in J['log'][self.nstatic:]:
            n = self._put(k, g, tuple(sorted(int(x) for x in self.G.img_lits(g, self.lits[k])))); assert n == 1
        assert self.log == J['log']


if __name__ == '__main__':
    S = int(sys.argv[1]); tl = float(sys.argv[2]) if len(sys.argv) > 2 else 120
    t0 = time.time(); E = Engine(boost=20); print('built', round(time.time() - t0, 1), flush=True)
    v, inf = E.kill(S, tl); print(v, {k: x for k, x in inf.items() if k not in ('sol', 'ok', 'gu', 'gv', 'okj', 'gj')}, E.stat, 'nlp', E.nlp, flush=True)
    if v == 'KILLED':
        pos, neg = E.shrink_core(inf['core'], inf['labels']); print('cube pos', show(pos), 'neg', show(neg), 'off-diagonal literals', bin((pos | neg) & ~DIAG).count('1'), round(time.time() - t0, 1))
    if v == 'FEASIBLE': print('D', {('%d%d' % (s // 6, s % 6)): round(x, 4) for s, x in inf['sol']['D'].items()}, 'eps', inf['sol']['eps'])
