#!/usr/bin/env python3
"""nscheme3.py (L-QT, round 4): the THRESHOLDED row dichotomy (TPROOF 12.1 item 4), diagonal form, k parameter sets with theta = 1/k each.
   C2_k(T,c,Z):  a word w' with colour c on a row of the T-class and colour r = x on AT MOST (1 - 1/k)|R_Z| rows of R_Z, Z = (x,x)     (mixed row  -k*mu(x,x,x) + (k-1)*D(x,x) >= 0)
   If C2_k is infeasible for the sets (T_i, c_i), i = 1..k (same Z), every such word has colour x on MORE than (1-1/k)|R_Z| rows, so each exceptional set Z0_i has fewer than |R_Z|/k rows
   and some row z of R_Z lies outside all of them: every word with colour a on z is in the intersection of the N_i (N_i = N of the pair complement{a, x, c_i, h_i}).
   C1_k(Z,a; sets):  a word with colour a on a row of R_Z in the intersection of the N_i, plus tree.     Both infeasible => support excluded on the region.
   python3 nscheme3.py NAME rows TL k [regions] [sym] [trees=none,ac] [budget=SEC] [only=d,c2]
 Search: for every (Z, a) first the instance with ALL admissible sets (an upper bound, not a proof unless their number is <= k); if infeasible, greedy removal down to k sets."""
import sys, os, json, time, itertools
import dq, diag_cover, nscheme2 as ns
HERE = ns.HERE; LOG = os.path.join(HERE, 'nscheme3.jsonl')
def C2k(S, hy, T, c, Z, k, tl, export=None):
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, T, c); I.add_mrow(n, {(Z[0], Z[1], Z[0]): -k}, {Z: -(k - 1)}); I.finalize(); res, it = I.run(tlimit=tl)
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name=os.path.basename(export)[:-5])
    return res
def scan(name, rows, S, hy, hs, rname, tl, k, trees, budget):
    Sset = set(S); t0 = time.time(); diag = [s for s in S if s[0] == s[1]]; good = {}
    for Z in diag:
        for T in diag:
            if T == Z: continue
            for c in range(6):
                if c in (T[0], Z[0]): continue
                if C2k(S, hy, T, c, Z, k, min(tl, 20)) == 'INFEASIBLE': good.setdefault(Z, []).append((T, c))
    ng = sum(len(v) for v in good.values()); print(name, rname, 'k=%d' % k, 'C2_k infeasible', ng, round(time.time() - t0, 1), flush=True); found = []; ntry = 0; hit = False
    for Z in good:
        for a in range(6):
            if a == Z[0]: continue
            sets = [(T, c) for T, c in good[Z] if a not in (c, T[0])]
            pairs = {}
            for T, c in sets: pairs.setdefault(tuple(sorted(set(range(6)) - {a, Z[0], c, T[0]})), []).append((T, c))
            if len(pairs) < 2: continue                                   # one pair only: this is the unthresholded scheme
            if time.time() - t0 > budget: hit = True; break
            cur = sorted(pairs); res = None
            def run(prs, tree, export=None):
                cd = tuple((s, p) for p in prs for s in (0, 1)); return ns.C1(S, hy, Z, a, cd, tree, tl, export=export)
            for tree in trees:
                ntry += 1; res = run(cur, tree)[0]
                if res != 'FEASIBLE': break
            rec = dict(name=name, S=rows, region=rname, hyps=hs, k=k, Z=list(Z), a=a, pairs_all=[list(p) for p in cur], tree=tree, C1_all=res, sec=round(time.time() - t0, 1))
            if res == 'INFEASIBLE':
                while len(cur) > k:                                           # greedy removal
                    for p in list(cur):
                        tryc = [q for q in cur if q != p]; ntry += 1
                        if run(tryc, tree)[0] == 'INFEASIBLE': cur = tryc; break
                    else: break
                rec['pairs_min'] = [list(p) for p in cur]; rec['proof'] = len(cur) <= k
                if len(cur) <= k:
                    tag = '%s_%s_k%d_C1_z%sa%d_%s_%s' % (name, rname, k, ns.cs(Z), a, ''.join('%d%d' % p for p in cur), tree.replace('+', '')); run(cur, tree, export=os.path.join(HERE, 'certs', tag + '.json')); c2s = []
                    for p in cur:
                        T, c = pairs[p][0]; t2 = '%s_%s_k%d_C2_t%sc%d_z%s' % (name, rname, k, ns.cs(T), c, ns.cs(Z)); C2k(S, hy, T, c, Z, k, 60, export=os.path.join(HERE, 'certs', t2 + '.json')); c2s.append(t2 + '.json')
                    found.append((tag + '.json', c2s)); rec['certs'] = found[-1]
            open(LOG, 'a').write(json.dumps(rec) + '\n'); print(json.dumps({x: y for x, y in rec.items() if x not in ('S', 'hyps')}), flush=True)
            if found: break
        if found or hit: break
    summ = dict(name=name, S=rows, region=rname, hyps=hs, k=k, trees=trees, summary=True, c2k_infeasible=ng, c1_runs=ntry, closing=found, budget_hit=hit, sec=round(time.time() - t0, 1))
    open(LOG, 'a').write(json.dumps(summ) + '\n'); print(name, rname, 'k=%d' % k, 'CLOSING:', found, 'runs', ntry, round(time.time() - t0, 1), flush=True)
if __name__ == '__main__':
    name = sys.argv[1]; rows = sys.argv[2]; S = sorted(dq.parse_S(rows)); tl = float(sys.argv[3]); k = int(sys.argv[4]); regions = sym = False; trees = ['none', 'ac']; budget = 1e9; only = None
    for x in sys.argv[5:]:
        if x == 'regions': regions = True
        elif x == 'sym': sym = True
        elif x.startswith('trees='): trees = x[6:].split(',')
        elif x.startswith('budget='): budget = float(x[7:])
        elif x.startswith('only='): only = tuple(int(y) for y in x[5:].split(','))
    G = diag_cover.stab(S); act = lambda g, cell: (g[0][cell[1]], g[0][cell[0]]) if g[1] else (g[0][cell[0]], g[0][cell[1]])
    def symh(Gr):
        tr = [(i, j) for i in range(6) for j in range(i + 1, 6) if any(sw == 0 and pi[i] == j and pi[j] == i and all(pi[q] == q for q in range(6) if q not in (i, j)) for pi, sw in Gr)]
        return [({(i, i): 1, (j, j): -1}, 0) for i, j in tr], ['%d%d>=%d%d' % (i, i, j, j) for i, j in tr]
    todo = [('free', [], [], G)]
    if regions:
        todo = []
        for P, orb in diag_cover.orbits(S):
            if only and P != only: continue
            todo.append(('act%d%d' % P, diag_cover.hyps(S, P[0], P[1]), ['%d%d>=%d%d' % (x, x, g, g) for x in P for g in diag_cover.active(S) if g not in P], [g for g in G if {g[0][P[0]], g[0][P[1]]} == set(P)]))
    for rname, hy, hs, Gr in todo:
        if sym: h2, s2 = symh(Gr); hy, hs, rname = hy + h2, hs + s2, rname + 's'
        scan(name, rows, S, hy, hs, rname, tl, k, trees, budget)
