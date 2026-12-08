# rgrow.py (L-QR): counterexample-guided growth of a two-level tree.
#   start: level-1 nodes  p_i = cov(root, cell_i, c_i)  and a list of conditional level-2 nodes per p_i;
#   loop:  run the coupled instance (hypotheses fixed).  INFEASIBLE -> export.  FEASIBLE -> read the (u,v,p_i)-types that carry
#          mass in the LP solution and add, for each such type sigma and each colour c3 allowed by MODE, the conditional node
#          cov(p_i, sigma, c3) ("if a row of type sigma exists, q covers one in colour c3").  Stop when nothing new can be added.
#   Every instance of the loop is a legal instance (DPROOF section 1); only the last one is certified.
#   MODE  out : c3 not in {sigma_u, sigma_v, sigma_p}     all : c3 != sigma_p
import sys, json, time
import dq, rlist, rtree
def grow(S, l1, hyps, tl, tag, l2=None, mode='out', rounds=8, cap_round=None, export=None, minagr=True, verbose=True, maxnew=200, state=None):
    """l1: list of ((a,b), c).  l2: dict index -> list of (sigma, c3).  Returns (result, record).
    state: path of a checkpoint.  If a round ends UNKNOWN (time), the tree and the cuts found so far are saved there; a later call with
    the same state file rebuilds the same instance, re-derives every saved cut from its integers (cut_clause) and continues."""
    import pickle, os
    l2 = {i: list(l2.get(i, [])) if l2 else [] for i in range(len(l1))}; t0 = time.time(); hist = []; warm = None; rd0 = 0
    if state and os.path.exists(state):
        st = pickle.load(open(state, 'rb')); l2 = st['l2']; warm = st['cuts']; hist = st['hist']; rd0 = st['round']
    for rd in range(rd0, rounds):
        left = tl - (time.time() - t0)
        if left <= 5: return 'UNKNOWN', dict(tag=tag, result='UNKNOWN', rounds=hist)
        I = dq.Inst(S, minagr=minagr, hyps=hyps); ps = []
        for (cell, c) in l1: ps.append(I.add_cov(0, cell, c))
        for i, p in enumerate(ps):
            for sig, c3 in l2[i]: I.add_cov(p, sig, c3)
        I.finalize()
        if warm:
            for rec, sy in warm[I.nstatic:]:
                cc = I.cut_clause(rec); assert cc is not None; I.add_cut(rec, cc, sym=sy)
            warm = None
            if verbose: print(tag, 'reloaded %d cuts in %.0f s' % (len(I.cuts), time.time() - t0), flush=True)
        left = tl - (time.time() - t0)                 # the reload of saved cuts counts against the budget of this invocation
        if left <= 20: return 'UNKNOWN', dict(tag=tag, result='UNKNOWN', rounds=hist, note='reload took the whole budget')
        res, it = I.run(tlimit=min(left, cap_round or left))
        hist.append(dict(round=rd, nodes=len(I.nodes), result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, sec=round(time.time() - t0, 1)))
        if verbose: print(tag, hist[-1], flush=True)
        if res == 'UNKNOWN' and state and I.unverified == 0:
            pickle.dump(dict(l2=l2, cuts=I.cuts, hist=hist, round=rd), open(state, 'wb'))
        if res == 'INFEASIBLE':
            rec = dict(tag=tag, result=res, rounds=hist, nodes=len(I.nodes), cuts=len(I.cuts), unverified=I.unverified, l1=[[list(c), x] for c, x in l1], l2={i: [[list(s), x] for s, x in v] for i, v in l2.items()})
            if export and I.unverified == 0:          # exported to the scratch directory first; large certificates are stored gzip-compressed only
                import rcert, rtree, os
                tmp = rtree.SCR + os.path.basename(export) + '.tmp'; I.export(tmp, name=tag); rcert.store(tmp, export); rec['cert'] = export
            return res, rec
        if res != 'FEASIBLE': return res, dict(tag=tag, result=res, rounds=hist)
        sol = I.model['sol']; new = 0; D = {'%d%d' % I.S[t]: round(v, 5) for t, v in sol[0].items()}
        for i, p in enumerate(ps):
            have = set(l2[i]); types = sorted(((v, tuple(int(x) for x in I.T[p][t])) for t, v in sol.get(p, {}).items()), reverse=True)
            for v, sig in types:
                for c3 in range(6):
                    if c3 == sig[2] or (mode == 'out' and c3 in sig): continue
                    if (sig, c3) not in have and new < maxnew: l2[i].append((sig, c3)); have.add((sig, c3)); new += 1
        hist[-1]['D'] = D; hist[-1]['new'] = new
        if not new:
            return 'RESISTS', dict(tag=tag, result='RESISTS', rounds=hist, D=D, l1=[[list(c), x] for c, x in l1], l2={i: [[list(s), x] for s, x in v] for i, v in l2.items()},
                                   types={i: [[list(int(x) for x in I.T[p][t]), round(v, 5)] for t, v in sol.get(p, {}).items()] for i, p in enumerate(ps)})
    return 'UNKNOWN', dict(tag=tag, result='UNKNOWN', rounds=hist)
