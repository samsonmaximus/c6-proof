#!/usr/bin/env python3
"""tri.py (L-QT): one-word instances of the triangle rule (NOTE3 section 4, TPROOF.md section 3).

A TRIANGLE is  classes T1,T2,T3 (lists of cells of S), colours (g1,c1,g2,c2,g3,c3) = the six colours, weights a_i/q with
a1+a2+a3 <= q.  Link i -> tgt(i):  1 -> 3, 3 -> 2, 2 -> 1.
Instance (i, cell):  w covers a row of (u,v)-type `cell` (a cell of T_i) in colour c_i, and
       q * mu_w( rows of T_j with w != g_j )  -  a_i * D(T_j)  >=  0 ,   j = tgt(i)          (the mixed row)
plus whatever design is hung around w (`design`):
   'one'  : the node (u,v,w) alone
   'sub'  : + the conditional words of the star designs: for every g with (g,g) in S, g not in {cell colours, c_i} and
            every c3 not in {g} + cell colours + {c_i}: IF a row of (u,v,w)-type (g,g,g) exists, a word covering one in c3
   'L1'   : + one word for every other coverage cell of S (coupled through D only)
"""
import sys, json, time, itertools
import dq

TGT = {1: 3, 3: 2, 2: 1}


def mrow_data(Tj, gj, a, q):
    """the mixed row of a link with target class Tj, colour gj, weight a/q, for a 3-word node (u,v,w)."""
    tco = {(s[0], s[1], x): q for s in Tj for x in range(6) if x != gj}
    dco = {tuple(s): a for s in Tj}
    return tco, dco


def build(S, hyps, cell, c, Tj, gj, a, q, design='one', minagr=True):
    I = dq.Inst(S, minagr=minagr, hyps=hyps); n = I.add_cov(0, tuple(cell), c); assert n == 1
    if design == 'sub':
        diag = [g for g in range(6) if (g, g) in I.Sset]; bad = set(cell) | {c}
        for g in diag:
            if g in bad: continue
            for c3 in range(6):
                if c3 == g or c3 in bad: continue
                I.add_cov(n, (g, g, g), c3)
    if design == 'L1':
        for (x, y) in sorted(I.Sset):
            for c2 in range(6):
                if c2 not in (x, y): I.add_cov(0, (x, y), c2)
    if a is not None:
        tco, dco = mrow_data(Tj, gj, a, q); I.add_mrow(n, tco, dco)
    I.finalize(); return I


def fixD(S, D, tot):
    """hypotheses pinning D = D/tot * lambda  (D: {cell: int}, every line sum = tot)."""
    S = sorted(S)
    for a in range(6):
        assert sum(D[s] for s in S if s[0] == a) == tot == sum(D[s] for s in S if s[1] == a), 'line sums'
    return [({s: tot}, D[s]) for s in S]


def run_one(S, hyps, cell, c, Tj, gj, a, q, design='one', tl=120, export=None, name=''):
    t0 = time.time(); I = build(S, hyps, cell, c, Tj, gj, a, q, design); res, it = I.run(tlimit=tl)
    rec = dict(name=name, cell=list(cell), c=c, Tj=[list(s) for s in Tj], gj=gj, a=a, q=q, design=design, nodes=len(I.nodes), result=res, it=it, cuts=len(I.cuts),
               unverified=I.unverified, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE':
        m = I.model; rec['D'] = {'%d%d' % I.S[t]: round(v, 5) for t, v in m['sol'][0].items()}
        rec['mu1'] = {''.join(map(str, I.T[1][t])): round(v, 5) for t, v in m['sol'][1].items()}
        rec['G'] = [list(p) for p in m['Gt']]
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name=name); rec['cert'] = export
    return rec, I


def max_eps(S, hyps, cell, c, Tj, gj, design='one', q=64, tl=60, lo=0, hi=None):
    """largest a/q (grid 1/q) for which the instance is FEASIBLE; returns (a_max/q, status).  a = 0 infeasible -> -1."""
    hi = q if hi is None else hi; cache = {}
    def feas(a):
        if a not in cache:
            rec, I = run_one(S, hyps, cell, c, Tj, gj, a, q, design, tl); cache[a] = rec['result']
        return cache[a]
    r0 = feas(lo)
    if r0 == 'INFEASIBLE': return -1.0 / q, 'dead', cache
    if r0 == 'UNKNOWN': return 1.0, 'unknown', cache
    if feas(hi) != 'INFEASIBLE': return hi / q, ('full' if cache[hi] == 'FEASIBLE' else 'unknown'), cache
    L, H = lo, hi
    while H - L > 1:
        M = (L + H) // 2; r = feas(M)
        if r == 'INFEASIBLE': H = M
        else: L = M
    return L / q, ('ok' if all(v != 'UNKNOWN' for v in cache.values()) else 'unknown'), cache
