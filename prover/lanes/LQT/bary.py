#!/usr/bin/env python3
"""bary.py (L-QT, round 5): the barycentre loop of the lead's NOTE8, one word (B1), for a small box around a fixed table D0 of a support S.
 Node w under the root (six cases: w has colour c on a row of the cell (0,0)).  F = node measures the engine finds feasible (rule of record on).  U = D x uniform is the barycentre.
 Loop: pool of feasible node measures -> LP: functional g in [-1,1]^types maximising the margin  min_i g.(m_i - U_i)  -> if the margin is 0, U is in the hull of the pool (decomposition printed);
 otherwise g is rounded to integers (20*g) and the engine is run with the mixed row   6*sum g mu_w <= sum_s (sum_m g(s,m)) D(s) + E*lam     (G(w) <= mean + E/6);
 all six cases INFEASIBLE -> D0's box is excluded by this row (sample-family certificates, family_hyps ['AVG']); a FEASIBLE witness joins the pool.
   python3 bary.py cls REGIONNAME [maxit]      takes D0 = the first FEASIBLE table of that region in nscheme2.jsonl;  afterwards tries the last g on the whole region (its hypotheses, no box)."""
import sys, os, json, time, itertools
import numpy as np
from scipy.optimize import linprog
import dq, sfam, grow_run
HERE = sfam.HERE
def masks():
    out = []
    for B in itertools.combinations(range(6), 3):
        if 0 in B: out.append((B, 'same')); out.append((B, 'mixed'))
    return out
def sc_with(m, TY, side):       # bisections through which w is split-compatible with u (side 0) or v (side 1), from the support of the node measure
    res = []
    for B, mode in masks():
        if all((((t[side] in B) == (t[2] in B)) if mode == 'same' else ((t[side] in B) != (t[2] in B))) for t, x in zip(TY, m) if x > 1e-7): res.append(''.join(map(str, B)) + ('=' if mode == 'same' else 'x'))
    return res
def case(S, hy, c, TY, row=None, tl=30, export=None, fam=('AVG',)):
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, (0, 0), c)
    if row: I.add_mrow(n, row[0], row[1])
    I.finalize(); res, it = I.run(tlimit=tl); m = D = None
    if res == 'FEASIBLE':
        s1 = I.model['sol'][1]; mm = {tuple(int(x) for x in I.T[1][k]): v for k, v in s1.items()}; m = np.array([mm.get(t, 0.0) for t in TY]); D = {I.S[t]: v for t, v in I.model['sol'][0].items()}
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name=os.path.basename(export)[:-5]); sfam.label(export, set(fam))
    return res, m, D
def mkrow(g, TY, S, E):
    tco = {t: -6 * int(x) for t, x in zip(TY, g) if x}; dco = {}
    for s in S:
        k = sum(int(x) for t, x in zip(TY, g) if t[:2] == s) + (E if s[0] == 0 else 0)
        if k: dco[s] = -k
    return tco, dco
def loop(S, hy, tag, maxit=60, log=None):
    TY = [(s[0], s[1], m) for s in S for m in range(6)]; pool = []; hist = []; g = None; E = None
    def U(D): return np.array([D[t[:2]] / 6.0 for t in TY])
    for c in range(6):
        res, m, D = case(S, hy, c, TY)
        if res == 'FEASIBLE': pool.append((c, m, U(D)))
    for it in range(maxit):
        if not pool: return dict(status='root infeasible in all six cases', it=it)
        A = np.array([m - u for c, m, u in pool]); n = len(TY)
        r = linprog(np.r_[np.zeros(n), -1.0], A_ub=np.c_[-A, np.ones(len(pool))], b_ub=np.zeros(len(pool)), bounds=[(-1, 1)] * n + [(None, 1)], method='highs'); delta = r.x[-1]
        if delta < 1e-6:
            k = len(pool); r2 = linprog(np.r_[np.zeros(k), np.ones(2 * n)], A_eq=np.r_[np.c_[A.T, np.eye(n), -np.eye(n)], np.c_[np.ones((1, k)), np.zeros((1, 2 * n))]], b_eq=np.r_[np.zeros(n), 1.0], bounds=[(0, None)] * (k + 2 * n), method='highs')
            w = r2.x[:k]; dec = []
            for (c, m, u), wt in sorted(zip(pool, w), key=lambda x: -x[1]):
                if wt > 5e-3: dec.append(dict(weight=round(float(wt), 3), case=c, agr_u=round(float(sum(x for t, x in zip(TY, m) if t[2] == t[0])), 3), agr_v=round(float(sum(x for t, x in zip(TY, m) if t[2] == t[1])), 3), sc_u=sc_with(m, TY, 0), sc_v=sc_with(m, TY, 1),
                                               colours={'%d%d' % s: ''.join(str(t[2]) for t, x in zip(TY, m) if t[:2] == s and x > 1e-7) for s in S}))
            return dict(status='IN HULL', it=it, pool=len(pool), residual=round(float(r2.fun), 6), decomposition=dec, last_margin=float(delta))
        g = np.round(20 * r.x[:n]).astype(int); dint = float(min(A @ g)); E = max(1, int(3 * dint))
        if 6 * dint <= E: g = np.round(200 * r.x[:n]).astype(int); dint = float(min(A @ g)); E = max(1, int(3 * dint))
        if 6 * dint <= E: return dict(status='rounding failed', it=it, margin=float(delta))
        row = mkrow(g, TY, S, E); new = 0; resl = []
        for c in range(6):
            res, m, D = case(S, hy, c, TY, row); resl.append(res[0])
            if res == 'FEASIBLE': pool.append((c, m, U(D))); new += 1
        hist.append((it, round(float(delta), 4), ''.join(resl), len(pool)))
        if log: print(tag, 'it', it, 'margin %.4f' % delta, ''.join(resl), 'pool', len(pool), flush=True)
        if new == 0: return dict(status=('EXCLUDED' if set(resl) == {'I'} else 'UNKNOWN in some case'), it=it, pool=len(pool), g={'%d%d%d' % t: int(x) for t, x in zip(TY, g) if x}, E=E, margin=float(delta), cases=''.join(resl), hist=hist[-3:])
    return dict(status='iteration limit', it=maxit, pool=len(pool), last_margin=float(delta), hist=hist[-5:])
if __name__ == '__main__':
    cls = int(sys.argv[1]); reg = sys.argv[2]; maxit = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3].isdigit() else 60; rec = None
    for l in open(os.path.join(HERE, 'nscheme2.jsonl')):
        r = json.loads(l)
        if r['name'] == 'c%d' % cls and r['region'] == reg and not r.get('summary') and r['C1'] == 'FEASIBLE' and r['tree'] == 'ac': rec = r; break
    S = sorted(dq.parse_S(rec['S'])); D0 = {(int(k[0]), int(k[1])): v for k, v in rec['D'].items()}
    box = [h for s in S for h in (({s: 1000}, int(round(1000 * D0[s])) - 2), ({s: -1000}, -(int(round(1000 * D0[s])) + 2)))]
    whole = 'region' in sys.argv
    if whole: box = [(sfam.t_hyp(S, x == 'thi') if x in ('tlo', 'thi') else grow_run.parse(S, x)) for x in rec['hyps']]          # the loop on the whole region: one functional for all tables (U depends on the witness's table)
    t0 = time.time(); out = loop(S, box, 'c%d %s' % (cls, 'region' if whole else 'box'), maxit, log=False); out['scope'] = 'region' if whole else 'box'; out.update(cls=cls, region=reg, D0=rec['D'], t=round(sum(v for k, v in D0.items() if k[0] == k[1]), 3), sec=round(time.time() - t0, 1))
    if out['status'] == 'EXCLUDED':                           # the same functional on the whole region (hypotheses of the region; the mean is a linear form in D)
        hy = [(sfam.t_hyp(S, x == 'thi') if x in ('tlo', 'thi') else grow_run.parse(S, x)) for x in rec['hyps']]; TY = [(s[0], s[1], m) for s in S for m in range(6)]
        g = [out['g'].get('%d%d%d' % t, 0) for t in TY]; row = mkrow(g, TY, S, out['E']); resl = []; Dw = None
        for c in range(6):
            res, m, D = case(S, hy, c, TY, row, 60, os.path.join(HERE, 'certs_sf', 'c%d_%s_AVG_c%d.json' % (cls, reg, c))); resl.append(res[0])
            if res == 'FEASIBLE' and Dw is None: Dw = {'%d%d' % k: round(v, 4) for k, v in D.items()}
        out['whole_region'] = ''.join(resl); out['whole_region_witness_D'] = Dw
    open(os.path.join(HERE, 'bary.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('decomposition', 'g', 'D0')})[:700])
    if out['status'] == 'IN HULL':
        for d in out['decomposition'][:12]: print('  ', d['weight'], 'case', d['case'], 'agr', d['agr_u'], d['agr_v'], 'sc_u', d['sc_u'][:3], 'sc_v', d['sc_v'][:3])
    if out['status'] == 'EXCLUDED': print('   g:', out['g'], 'E', out['E'])
