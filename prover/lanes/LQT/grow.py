#!/usr/bin/env python3
"""grow.py (L-QT, round 2): counterexample-guided growth of a two-level tree, after L-QR's rgrow.py (own copy; mixed rows added).
  level 1: p_i = cov(root, cell_i, c_i)  (unconditional);  optional mixed row on node 1 (a triangle link, tri.mrow_data);
  loop:    run the coupled instance under the hypotheses.  INFEASIBLE -> export.  FEASIBLE -> for every (u,v,p_i)-type sigma that carries
           mass in the LP solution and every colour c3 allowed by MODE add the conditional node cov(p_i, sigma, c3)
           ("if a row of type sigma exists, a word q covers one such row in colour c3").   Stop when nothing new can be added (RESISTS).
  MODE  out: c3 not in {sigma_u, sigma_v, sigma_p}      all: c3 != sigma_p
Every instance of the loop is a legal instance (DPROOF section 1; with a mixed row: TPROOF section 2); only the last one is certified,
by tqverify.py (plain) or tqbundle.py (triangle link)."""
import sys, os, json, time
import dq
def grow(S, l1, hyps, tl, tag='', l2=None, mode='out', rounds=8, cap_round=None, export=None, mrow=None, maxnew=200, verbose=False, minagr=True):
    l2 = {i: list((l2 or {}).get(i, [])) for i in range(len(l1))}; t0 = time.time(); hist = []
    for rd in range(rounds):
        left = tl - (time.time() - t0)
        if left <= 3: return 'UNKNOWN', dict(tag=tag, result='UNKNOWN', rounds=hist, l2=l2)
        I = dq.Inst(S, minagr=minagr, hyps=hyps); ps = [I.add_cov(0, tuple(cell), c) for (cell, c) in l1]
        for i, p in enumerate(ps):
            for sig, c3 in l2[i]: I.add_cov(p, sig, c3)
        if mrow is not None: I.add_mrow(ps[0], mrow[0], mrow[1])
        I.finalize(); res, it = I.run(tlimit=min(left, cap_round or left))
        hist.append(dict(round=rd, nodes=len(I.nodes), result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, sec=round(time.time() - t0, 1)))
        if verbose: print(tag, hist[-1], flush=True)
        if res == 'INFEASIBLE':
            rec = dict(tag=tag, result=res, rounds=hist, nodes=len(I.nodes), cuts=len(I.cuts), unverified=I.unverified, l1=[[list(c), x] for c, x in l1], l2={i: [[list(s), x] for s, x in v] for i, v in l2.items()})
            if export and I.unverified == 0: I.export(export, name=tag); rec['cert'] = export
            return res, rec
        if res != 'FEASIBLE': return res, dict(tag=tag, result=res, rounds=hist, l2=l2)
        sol = I.model['sol']; new = 0; D = {'%d%d' % I.S[t]: round(v, 5) for t, v in sol[0].items()}
        for i, p in enumerate(ps):
            have = set(l2[i]); types = sorted(((v, tuple(int(x) for x in I.T[p][t])) for t, v in sol.get(p, {}).items()), reverse=True)
            for v, sig in types:
                for c3 in range(6):
                    if c3 == sig[2] or (mode == 'out' and c3 in sig): continue
                    if (sig, c3) not in have and new < maxnew: l2[i].append((sig, c3)); have.add((sig, c3)); new += 1
        hist[-1]['D'] = D; hist[-1]['new'] = new
        if not new:
            return 'RESISTS', dict(tag=tag, result='RESISTS', rounds=hist, D=D, l2=l2, types={i: [[list(int(x) for x in I.T[p][t]), round(v, 5)] for t, v in sol.get(p, {}).items()] for i, p in enumerate(ps)})
    return 'UNKNOWN', dict(tag=tag, result='UNKNOWN', rounds=hist, l2=l2)
