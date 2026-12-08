#!/usr/bin/env python3
"""nscheme2.py (L-QT, round 4): the ROW DICHOTOMY in general form (TPROOF section 12) for an arbitrary support S.
 Parameters:  Z-cell (x,y) in S, colours a (not x, not y) and r;  T-cell (x',y') in S, colour c (not x', not y');  a, r, c pairwise distinct.
   U-side pair  {e,f}   = complement of {a,r,c,x'}   (defined when x' is outside {a,r,c})
   V-side pair  {e',f'} = complement of {a,r,c,y'}   (defined when y' is outside {a,r,c})
   N := words w with no row y where {u(y), w(y)} = {e,f} and no row y where {v(y), w(y)} = {e',f'}   (only the defined sides)
   C2:  a word w' covering a row of the T-cell in colour c with w' != r on ALL rows of the Z-cell    (zero row on the type (x,y,r))
   C1:  a word w of N covering a row of the Z-cell in colour a, plus a small tree of conditional words below w
 Lemma 12.1: if C1 and C2 are both infeasible on a region of D-space, no covering RF family has a pair of record with support S and D in the region.
 Regions:  none (hypothesis-free)  or  the cover H(d,c2) by the two largest active diagonal cells (diag_cover.py; one pair per orbit of Stab(S)).
   python3 nscheme2.py NAME 'rowstring' TL [mode=diag|full] [regions] [trees=none,ac,all] [first] [budget=SEC] [only=d,c2]
 mode=diag: both cells diagonal and r = x (the form of section 11);  mode=full: all cells, all r.
 Trees below w (conditional words: IF a row of (u,v,w)-type (g,g,g) exists, a word covers one such row in colour c3):
   none;  ac: g in {x, y, a}, c3 != g;  all: every g, c3 != g  (contains the hand tree, T^c, T^{ac}, T^pin).
 Resumable per (name, region, mode): a summary record in nscheme2.jsonl marks a finished region."""
import sys, os, json, time, itertools
import dq, diag_cover
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.environ.get('NS_LOG', os.path.join(HERE, 'nscheme2.jsonl')); CERTS = os.environ.get('NS_CERTS', os.path.join(HERE, 'certs'))     # both can be redirected (PC job)
MC = os.environ.get('NS_MC') == '1'                         # sample-family mode: mass coverage rows (TPROOF section 13)
def sides(a, r, c, T):
    out = []
    for side in (0, 1):
        used = {a, r, c, T[side]}
        if len(used) == 4: out.append((side, tuple(sorted(set(range(6)) - used))))
    return tuple(out)
def ntypes(S, conds):
    return {(s[0], s[1], m): -1 for s in S for m in range(6) for side, pr in conds if {s[side], m} == set(pr)}
def tree_nodes(tree, Z, a, Sset):
    out = []; pinned = [g for g in range(6) if (g, g) in Sset and g not in diag_cover.active(Sset)]
    for tr in tree.split('+'):
        if tr == 'none': continue
        elif tr == 'ac': out += [((g, g, g), c3) for g in sorted({Z[0], Z[1], a}) for c3 in range(6) if c3 != g]
        elif tr == 'c': out += [((a, a, a), c3) for c3 in range(6) if c3 != a]
        elif tr == 'hand': out += [((g, g, g), c3) for g in range(6) if g not in (Z[0], Z[1], a) for c3 in range(6) if c3 not in (Z[0], Z[1], a, g)]
        elif tr == 'pin': out += [((g, g, g), c3) for g in pinned for c3 in range(6) if c3 != g]
        elif tr == 'all': out += [((g, g, g), c3) for g in range(6) for c3 in range(6) if c3 != g]
        else: raise ValueError(tr)
    res = []
    for x in out:
        if x[0][:2] in Sset and x[0] != (Z[0], Z[1], a) and x not in res: res.append(x)
    return res
def C2(S, hy, T, c, Z, r, tl, export=None):
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, T, c); I.add_mrow(n, {(Z[0], Z[1], r): -1}, {})
    if MC: import sfam; sfam.mc_row(I, n)
    I.finalize(); res, it = I.run(tlimit=tl)
    if res == 'INFEASIBLE' and export and I.unverified == 0:
        I.export(export, name=os.path.basename(export)[:-5])
        if MC: sfam.label(export, {'MC'})
    return res, len(I.cuts)
def C1(S, hy, Z, a, conds, tree, tl, export=None):
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, Z, a); I.add_mrow(n, ntypes(S, conds), {})
    for sig, c3 in tree_nodes(tree, Z, a, set(S)): I.add_cov(n, sig, c3)
    if MC: import sfam; sfam.add_mc(I, skip=[n])
    I.finalize(); res, it = I.run(tlimit=tl); D = None
    if res == 'FEASIBLE': D = {'%d%d' % I.S[t]: round(v, 4) for t, v in I.model['sol'][0].items()}
    if res == 'INFEASIBLE' and export and I.unverified == 0:
        I.export(export, name=os.path.basename(export)[:-5])
        if MC and len(I.nodes) > 2: sfam.label(export, {'MC'})
    return res, len(I.cuts), len(I.nodes), D
def act(g, cell): return (g[0][cell[1]], g[0][cell[0]]) if g[1] else (g[0][cell[0]], g[0][cell[1]])
def cs(cell): return '%d%d' % cell
def cstr(conds): return ''.join('%s%d%d' % ('uv'[s], p[0], p[1]) for s, p in conds)
def scan(name, rows, S, hy, hs, rname, G, tl, mode, trees, first, budget):
    Sset = set(S); t0 = time.time(); c2 = {}; seen = {}
    cells = [s for s in S if s[0] == s[1]] if mode == 'diag' else list(S)
    for T in cells:
        for c in range(6):
            if c in T: continue
            for Z in cells:
                for r in ([Z[0]] if mode == 'diag' else range(6)):
                    if r == c or (mode == 'diag' and Z == T): continue
                    key = min((act(g, T), g[0][c], act(g, Z), g[0][r]) for g in G)
                    if key not in seen: seen[key] = C2(S, hy, T, c, Z, r, min(tl, 30))[0]
                    c2[(T, c, Z, r)] = seen[key]
    good = sorted(k for k, v in c2.items() if v == 'INFEASIBLE'); unk2 = sum(1 for v in c2.values() if v == 'UNKNOWN')
    print(name, rname, mode, 'C2 infeasible', len(good), 'of', len(c2), '(%d engine runs, %d unknown)' % (len(seen), unk2), round(time.time() - t0, 1), flush=True)
    cand = {}
    for T, c, Z, r in good:
        for a in range(6):
            if a in Z or a in (r, c): continue
            cd = sides(a, r, c, T)
            if cd: cand.setdefault((Z, a, cd), []).append((T, c, r))
    order = sorted(cand, key=lambda k: (-len(k[2]), k)); found = []; done = {}; ntry = 0; feasD = None; unk = 0; hit = False
    for Z, a, cd in order:
        if time.time() - t0 > budget: hit = True; break
        key = min((act(g, Z), g[0][a], tuple(sorted(((s ^ g[1]), tuple(sorted((g[0][p[0]], g[0][p[1]])))) for s, p in cd))) for g in G)
        if key in done: continue
        # a candidate with FEWER conditions than a feasible one on the same (Z, a) is feasible too: skip
        if any(k[0] == Z and k[1] == a and set(cd) < set(k[2]) and v == 'FEASIBLE' for k, v in done.items() if isinstance(k[2], tuple) and len(k) == 4): continue
        res = None
        for tree in trees:
            tag = '%s_%s_C1_z%sa%d_%s_%s' % (name, rname, cs(Z), a, cstr(cd), tree); ntry += 1
            res, cuts, nodes, D = C1(S, hy, Z, a, cd, tree, tl, export=os.path.join(CERTS, tag + '.json'))
            out = dict(name=name, S=rows, region=rname, hyps=hs, mode=mode, Z=list(Z), a=a, conds=[[s, list(p)] for s, p in cd], tree=tree, c2=[[list(T), c, r] for T, c, r in cand[(Z, a, cd)]],
                       C1=res, cuts=cuts, nodes=nodes, D=D, cert=(tag + '.json' if res == 'INFEASIBLE' else None), sec=round(time.time() - t0, 1))
            open(LOG, 'a').write(json.dumps(out) + '\n')
            if res != 'FEASIBLE': print(json.dumps({k: v for k, v in out.items() if k not in ('S', 'D', 'hyps')}), flush=True)
            if res == 'FEASIBLE' and tree == trees[-1] and feasD is None: feasD = dict(Z=list(Z), a=a, conds=cstr(cd), tree=tree, D=D)
            if res != 'FEASIBLE': break
        done[key] = res; done[(Z, a, cd, 0)] = res
        if res == 'UNKNOWN': unk += 1
        if res == 'INFEASIBLE':
            T, c, r = cand[(Z, a, cd)][0]; t2 = '%s_%s_C2_t%sc%d_z%sr%d' % (name, rname, cs(T), c, cs(Z), r)
            C2(S, hy, T, c, Z, r, 60, export=os.path.join(CERTS, t2 + '.json')); found.append((tag + '.json', t2 + '.json'))
            if first: break
    summ = dict(name=name, S=rows, region=rname, hyps=hs, mode=mode, trees=trees, summary=True, c2_infeasible=len(good), c2_total=len(c2), c2_unknown=unk2, c2_patterns=sorted({(cs(T), c, cs(Z), r) for T, c, Z, r in good})[:60],
                c1_candidates=len(cand), c1_runs=ntry, c1_unknown=unk, closing=found, feasible_example=feasD, sec=round(time.time() - t0, 1), budget_hit=hit)
    open(LOG, 'a').write(json.dumps(summ) + '\n'); print(name, rname, mode, 'CLOSING:', found[:2], 'C1 cand', len(cand), 'runs', ntry, 'unknown', unk, 'budget_hit', hit, round(time.time() - t0, 1), flush=True)
    return found
if __name__ == '__main__':
    name = sys.argv[1]; rows = sys.argv[2]; S = sorted(dq.parse_S(rows)); tl = float(sys.argv[3]); mode = 'diag'; regions = False; sym = False; extra = []; rtag = ''; trees = ['none', 'ac', 'all']; first = False; budget = 1e9; only = None
    for x in sys.argv[4:]:
        if x.startswith('mode='): mode = x[5:]
        elif x == 'regions': regions = True
        elif x == 'sym': sym = True
        elif x.startswith('hyp='): extra.append(x[4:])
        elif x.startswith('rtag='): rtag = x[5:]
        elif x.startswith('trees='): trees = x[6:].split(',')
        elif x == 'first': first = True
        elif x.startswith('budget='): budget = float(x[7:])
        elif x.startswith('only='): only = tuple(int(y) for y in x[5:].split(','))
        else: raise ValueError(x)
    G = diag_cover.stab(S); fin = {}
    if os.path.exists(LOG):
        for l in open(LOG):
            r = json.loads(l)
            if r.get('summary') and r['name'] == name and r['mode'] == mode and (r['closing'] or r['trees'] == trees): fin[r['region']] = bool(r['closing'])
    def symh(Gr):      # WLOG order inside the classes of colours that are interchangeable by transpositions of the region's group (Lemma 2.1 of RPROOF)
        tr = [(i, j) for i in range(6) for j in range(i + 1, 6) if any(sw == 0 and pi[i] == j and pi[j] == i and all(pi[k] == k for k in range(6) if k not in (i, j)) for pi, sw in Gr)]
        return [({(i, i): 1, (j, j): -1}, 0) for i, j in tr], ['%d%d>=%d%d' % (i, i, j, j) for i, j in tr]
    def inv(Gr, hy):   # the elements of Gr that map the set of hypotheses onto itself
        key = lambda h: (tuple(sorted(h[0].items())), h[1]); H = {key(h) for h in hy}
        return [g for g in Gr if {key(({act(g, cell): co for cell, co in h[0].items()}, h[1])) for h in hy} == H]
    if not regions: todo = [('free', [], [], G)]
    else:
        todo = []
        for P, orb in diag_cover.orbits(S):
            if only and P != only: continue
            hy = diag_cover.hyps(S, P[0], P[1]); hs = ['%d%d>=%d%d' % (x, x, g, g) for x in P for g in diag_cover.active(S) if g not in P]
            todo.append(('act%d%d' % P, hy, hs, [g for g in G if {g[0][P[0]], g[0][P[1]]} == set(P)]))
    if extra:          # extra region hypotheses 'xy>=zw' (D(x,y) >= D(z,w)); the cover argument for them is made in the text.  The group keeps the elements that fix them.
        import grow_run
        import sfam
        eh = [(sfam.tok(S, x) if x in sfam.TOK else grow_run.parse(S, x)) for x in extra]      # tlo / thi: t = agr(u,v) <= / >= 2 lam (1 + 1/50)
        todo = [(rname + '_' + rtag, hy + eh, hs + extra, inv(Gr, eh)) for rname, hy, hs, Gr in todo]
    if sym:
        t2 = []
        for rname, hy, hs, Gr in todo:
            h2, s2 = symh(Gr); t2.append((rname + 's', hy + h2, hs + s2, inv(Gr, hy + h2)))
        todo = t2
    for rname, hy, hs, Gr in todo:
        if rname in fin: print(name, rname, mode, 'already done, closed =', fin[rname]); continue
        scan(name, rows, S, hy, hs, rname, Gr, tl, mode, trees, first, budget)
