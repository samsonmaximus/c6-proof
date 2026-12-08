#!/usr/bin/env python3
"""sfam.py (L-QT, round 5): SAMPLE-FAMILY hypotheses as mixed rows (TPROOF section 13; lead's NOTE7).  They hold for the families J_m of i.i.d. columns of a kernel, NOT for finite covering families.
 (MC) mass coverage: the word of a coverage node n = cov(P, sigma, a) may be chosen with  mu_n(sigma, a) >= mu_P(sigma)/12.
      Under the root: 12*mu_n(s, a) - D(s) >= 0.   Deeper: 12*mu_n(sigma, a) - sum_b mu_n(sigma, b) >= 0  (no D-part).
 (AW) average word: a word w with agr(u,w) + agr(v,w) <= 2 lam (1 + 1/100):   101*lam - 50*agr(u,w) - 50*agr(v,w) >= 0,  lam = the line sum of row 0 of D.
      (AWu) one-sided: agr(u,w) <= lam (1 + 1/100):  101*lam - 100*agr(u,w) >= 0.
      A node needs a requirement; the average word has SOME colour on the rows of a fixed cell s, so the instance is run for each of the six types (s, c): six cases.
 Region hypotheses on t = agr(u,v) = sum_g D(g,g):  t >= 2 lam (1 + 1/50)  is  ({(g,g): 50}, 102);  t <= 2 lam (1 + 1/50)  is  ({(g,g): -50}, -102).
 Every certificate written through this module gets the field family_hyps (list of 'MC', 'AW', 'AWu')."""
import os, json, time
import dq
HERE = os.path.dirname(os.path.abspath(__file__))
def mc_row(I, n):
    nd = I.nodes[n]; P = nd['parents'][0]; req = tuple(nd['req']); sig = req[:-1]
    if P == 0: I.add_mrow(n, {req: 12}, {(sig[0], sig[1]): 1})
    else:
        ok = {tuple(int(y) for y in x) for x in I.T[n]}; tco = {sig + (b,): -1 for b in range(6) if sig + (b,) in ok}
        tco[req] = tco.get(req, 0) + 12; I.add_mrow(n, tco, {})
def add_mc(I, skip=()):
    for nd in list(I.nodes):
        if nd['id'] != 0 and nd['req'] is not None and len(nd['parents']) == 1 and nd['id'] not in skip: mc_row(I, nd['id'])
def t_hyp(S, hi=True, kap=102): return ({(g, g): (50 if hi else -50) for g in range(6) if (g, g) in S}, (kap if hi else -kap))          # 50 t >= kap lam  (kap = 102: 2.04 lam;  kap = 51: 1.02 lam)
TOK = {'tlo': (False, 102), 'thi': (True, 102), 't1lo': (False, 51), 't1hi': (True, 51)}
def tok(S, x): return t_hyp(S, *TOK[x])
def aw_row(I, n, S, kind='AW'):
    co = {}
    for (s0, s1) in S:
        for m in range(6):
            k = (50 * ((m == s0) + (m == s1))) if kind == 'AW' else (100 * (m == s0)) if kind == 'AWu' else (100 * (m == s1))
            if k: co[(s0, s1, m)] = -k
    I.add_mrow(n, co, {(0, b): -101 for b in range(6) if (0, b) in S})
def label(path, fam):
    J = json.load(open(path)); J['family_hyps'] = sorted(fam); json.dump(J, open(path, 'w'))
def finish(I, tl, export, fam):
    I.finalize(); t0 = time.time(); res, it = I.run(tlimit=tl); D = None
    if res == 'FEASIBLE': D = {'%d%d' % I.S[t]: round(v, 4) for t, v in I.model['sol'][0].items()}
    cert = None
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name=os.path.basename(export)[:-5]); label(export, fam); cert = os.path.basename(export)
    return dict(result=res, cuts=len(I.cuts), nodes=len(I.nodes), D=D, cert=cert, sec=round(time.time() - t0, 1))
def tree_g(I, n, S, colours):       # conditional words on the types (g,g,g) of a depth-1 node n, g in colours, every colour c3 != g
    for g in colours:
        if (g, g) in S:
            for c3 in range(6):
                if c3 != g and (g, g, g) != tuple(I.nodes[n]['req']): I.add_cov(n, (g, g, g), c3)
def inst_aw(S, hy, cell, c, kind='AW', tree=(), mc=True, tl=60, export=None, second=None):
    """average word w = node 1 with the type (cell, c) present; optional conditional words on (g,g,g), g in tree; MC on the coverage nodes below (never on the average word itself: no joint bound).
       second = (cell2, c2, kind2): a second, independent average word under the root."""
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, cell, c); aw_row(I, n, S, kind); skip = [n]
    if second: n2 = I.add_cov(0, second[0], second[1]); aw_row(I, n2, S, second[2]); skip.append(n2)
    tree_g(I, n, S, tree)
    if mc: add_mc(I, skip=skip)
    return finish(I, tl, export, {kind} | ({'MC'} if mc and tree else set()) | ({second[2]} if second else set()))
def inst_L1(S, hy, mc=True, tl=60, export=None):
    I = dq.Inst(S, minagr=True, hyps=hy)
    for s in S:
        for col in range(6):
            if col not in s: I.add_cov(0, s, col)
    if mc: add_mc(I)
    return finish(I, tl, export, {'MC'} if mc else set())
