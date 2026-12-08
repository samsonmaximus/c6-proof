#!/usr/bin/env python3
"""wl.py (L-QD): WORD-LEVEL cross-check of a tree instance at a given N with a fixed pair matrix D (own encoder; no engine
code).  Depth <= 2 trees of coverage nodes (a conditional node must hang under an unconditional level-1 node).

Variables W(i,x,c) (word i >= 2 has colour c at row x), one-hot, exactly k per colour.  u = 0^k 1^k .. 5^k, v laid out
from D.  Pair-support upper bounds q(i,j,a,b) <- W(i,x,a) & W(j,x,b); rainbow hexagons excluded through the q's for every
triple of words inside a node (exact for fixed words); min-agreement for every pair inside a node:  G or one of 20
sc-selectors,  G -> at least t agreement rows.  Requirement of cov(P, sigma, c): some row of P-type sigma where the new
word has colour c; for a conditional node only if sigma is present in P.  (A word whose node does not exist may be taken
equal to u, which satisfies every clause it occurs in, so the instance is satisfiable iff the configuration exists at
this N and D.)
   python3 wl.py inst.json 'D rows as 6 comma-separated strings of 6 ints' [timeout]
"""
import sys, json, itertools, subprocess, os, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
CAD = '/home/user/erdos811-workspace/solvers/cadical/build/cadical'
def encode(J, D, minagr=None):
    S = {tuple(s) for s in J['S']}; assert S == {(a, b) for a in range(6) for b in range(6) if D[a][b]}
    k = sum(D[0]); assert all(sum(r) == k for r in D) and all(sum(D[a][b] for a in range(6)) == k for b in range(6)); N = 6 * k
    u = [a for a in range(6) for _ in range(k)]; v = [b for a in range(6) for b in range(6) for _ in range(D[a][b])]; t = sum(D[a][a] for a in range(6))
    nodes = J['nodes']; nw = 1 + max(max(n['words']) for n in nodes); vp = IDPool(); cl = []; minagr = J['minagr'] if minagr is None else minagr
    W = lambda i, x, c: vp.id(('W', i, x, c)); fixed = {0: u, 1: v}
    def lit(i, x, c):            # literal or constant True/False
        if i in fixed: return fixed[i][x] == c
        return W(i, x, c)
    for i in range(2, nw):
        for x in range(N):
            cl.append([W(i, x, c) for c in range(6)])
            for c, d in itertools.combinations(range(6), 2): cl.append([-W(i, x, c), -W(i, x, d)])
        for c in range(6): cl += CardEnc.equals(lits=[W(i, x, c) for x in range(N)], bound=k, vpool=vp, encoding=EncType.seqcounter).clauses
    pairs = set(); triples = set()
    for n in nodes:
        for p in itertools.combinations(n['words'], 2):
            if p != (0, 1): pairs.add(p)
        triples |= set(itertools.combinations(n['words'], 3))
    q = lambda i, j, a, b: vp.id(('q', i, j, a, b))
    for (i, j) in sorted(pairs):
        for x in range(N):
            for a in range(6):
                la = lit(i, x, a)
                if la is False: continue
                for b in range(6):
                    lb = lit(j, x, b)
                    if lb is False: continue
                    cl.append([q(i, j, a, b)] + ([-la] if la is not True else []) + ([-lb] if lb is not True else []))
    for (i, j, l) in sorted(triples):
        for (a, b, c, d, e, f) in itertools.permutations(range(6)):
            lits = []; skip = False
            for (x, y, cx, cy) in ((i, l, a, f), (i, j, b, c), (j, l, d, e)):
                if (x, y) == (0, 1):
                    if (cx, cy) not in S: skip = True
                else: lits.append(-q(x, y, cx, cy))
            if not skip: cl.append(lits)
    if minagr:
        masks = []
        for B in itertools.combinations(range(6), 3):
            if 0 in B: masks += [{(a, b) for a in range(6) for b in range(6) if (a in B) == (b in B)}, {(a, b) for a in range(6) for b in range(6) if (a in B) != (b in B)}]
        for (i, j) in sorted(pairs):
            G = vp.id(('G', i, j)); sel = [vp.id(('sel', i, j, m)) for m in range(20)]; cl.append([G] + sel)
            for m, M in enumerate(masks):
                for a in range(6):
                    for b in range(6):
                        if (a, b) not in M: cl.append([-sel[m], -q(i, j, a, b)])
            es = []
            for x in range(N):
                e = vp.id(('e', i, j, x)); es.append(e)
                for c in range(6):                # e -> (W_i = c -> W_j = c)
                    li, lj = lit(i, x, c), lit(j, x, c)
                    if li is False or lj is True: continue
                    cl.append([-e] + ([-li] if li is not True else []) + ([lj] if lj is not False else []))
            for c_ in CardEnc.atleast(lits=es, bound=t, vpool=vp, encoding=EncType.seqcounter).clauses: cl.append([-G] + c_)
    for n in nodes[1:]:
        assert len(n['parents']) == 1 and len(n['new']) == 1, 'wl.py handles coverage nodes only'
        P = nodes[n['parents'][0]]; req = n['req']; sig = req[:-1]; w = n['new'][0]; rows = [x for x in range(N) if (u[x], v[x]) == (sig[0], sig[1])]
        rs = []
        for x in rows:
            r = vp.id(('r', n['id'], x)); rs.append(r); cl.append([-r, W(w, x, req[-1])])
            for y, c in zip(P['words'][2:], sig[2:]): cl.append([-r, W(y, x, c)])
        if n['trig'] is None:
            assert P['id'] == 0 or P['req'] == sig; cl.append(rs)
        else:
            assert P['trig'] is None and P['parents'] == [0]
            pres = vp.id(('pres', P['id'], tuple(sig)))
            for x in rows: cl.append([pres] + [-W(y, x, c) for y, c in zip(P['words'][2:], sig[2:])])
            cl.append([-pres] + rs)
    return cl, vp, (u, v, N, k, nw)
def solve(J, D, tmo=300, tag='wl', scr='/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd'):
    t0 = time.time(); cl, vp, (u, v, N, k, nw) = encode(J, D); cnf = '%s/%s_%d.cnf' % (scr, tag, os.getpid()); sol = cnf + '.sol'
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (vp.top, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    r = subprocess.run([CAD, '-q', '--modelalllits=1', '-t', str(int(tmo)), '-w', sol, cnf], capture_output=True, text=True)
    res = 'UNKNOWN'; words = None
    if os.path.exists(sol):
        L = open(sol).read().split('\n')
        if L[0].startswith('s SAT'):
            res = 'SAT'; M = set()
            for l in L[1:]:
                if l.startswith('v'): M |= {int(x) for x in l.split()[1:] if int(x) > 0}
            assert all(any((l in M) if l > 0 else (-l not in M) for l in c) for c in cl), 'decoded model does not satisfy the CNF'
            words = {0: ''.join(map(str, u)), 1: ''.join(map(str, v))}
            for i in range(2, nw): words[i] = ''.join(str(next(c for c in range(6) if vp.id(('W', i, x, c)) in M)) for x in range(N))
        elif L[0].startswith('s UNSAT'): res = 'UNSAT'
        os.remove(sol)
    os.remove(cnf)
    return res, words, dict(N=N, vars=vp.top, clauses=len(cl), sec=round(time.time() - t0, 1))
