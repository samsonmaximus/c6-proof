# gen.py (L-QD): generic designs for an arbitrary support, and a batch runner.
#   design 'L1'   : one cov word for every coverage cell (a,b;c), c not in {a,b}; coupled through D only   (depth 1)
#   design 'L1d'  : diagonal cells only
#   design 'L2g'  : L1 + for every level-1 word p of a DIAGONAL cell (a,a;c) and every g with (g,g) in S, g not in {a,c}:
#                   conditional words covering a row of (u,v,p)-type (g,g,g) in every colour c3 not in {g, a, c} ... (see code)
#   design 'L2go' : L2g + order guards (guarded comparisons of off-diagonal cells in one line of D); 'L2dgo': diagonal level-1 cells only
#   design 'RG'   : L1 + join nodes (u,v,s,s') for every two words of one DIAGONAL row type (same row); 'RGa': all row types
#   python3 gen.py MASK|rowstring DESIGN [tl]
import sys, time, json, itertools
import dq
def Sof(x):
    if isinstance(x, str) and '/' in x: return dq.parse_S(x)
    m = int(x); return {(a, b) for a in range(6) for b in range(6) if (m >> (6 * a + b)) & 1}
def order_guards(S):
    """guarded comparisons D(s) <= D(s') for two off-diagonal cells of one row, or of one column, of D."""
    gh = []; gcl = []; idx = {}
    for side in (0, 1):
        for a in range(6):
            line = [(a, b) if side == 0 else (b, a) for b in range(6) if b != a and (((a, b) if side == 0 else (b, a)) in S)]
            for s1, s2 in itertools.permutations(line, 2): idx[(s1, s2)] = len(gh); gh.append(({s2: 1, s1: -1}, 0))
            for s1, s2 in itertools.combinations(line, 2): gcl.append((idx[(s1, s2)], idx[(s2, s1)]))
    return gh, gcl
def build(S, design='L1', minagr=True, hyps=()):
    gh, gcl = order_guards(S) if design.endswith('o') else ([], [])
    I = dq.Inst(S, minagr=minagr, hyps=hyps, ghyps=gh, gcl=gcl); diag = [a for a in range(6) if (a, a) in S]
    for (a, b) in sorted(S):
        if design in ('L1d', 'L2dgo') and a != b: continue
        for c in range(6):
            if c in (a, b): continue
            n = I.add_cov(0, (a, b), c)
            if design.startswith('L2') and a == b:
                for g in diag:
                    if g in (a, c): continue
                    for c3 in range(6):
                        if c3 == g: continue
                        if 'all' not in design and c3 in (a, c): continue      # the hand design of the star: c3 outside {a, c, g}
                        I.add_cov(n, (g, g, g), c3)
    if design.startswith('RG'):      # row groups: the words of one row type are chosen on ONE row; 4-word join nodes for the pairs
        for (a, b) in sorted(S):
            if a != b and design != 'RGa': continue
            cs = [c for c in range(6) if c not in (a, b)]
            for c1, c2 in itertools.combinations(cs, 2): I.add_join([I.add_cov(0, (a, b), c1), I.add_cov(0, (a, b), c2)], req=(a, b, c1, c2))
    I.finalize(); return I
def run(S, design, tl, tag='', export=None, verbose=0, **kw):
    t0 = time.time(); I = build(S, design, **kw); tb = time.time() - t0
    res, it = I.run(tlimit=tl, verbose=verbose)
    rec = dict(tag=tag, design=design, cells=len(S), nodes=len(I.nodes), auts=len(I.auts()), result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, nlp=I.nlp, stat=I.stat, build=round(tb, 1), sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE': rec['D'] = {'%d%d' % I.S[t]: round(v, 4) for t, v in I.model['sol'][0].items()}
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name='%s %s' % (tag, design)); rec['cert'] = export
    return rec, I
if __name__ == '__main__':
    S = Sof(sys.argv[1]); design = sys.argv[2]; tl = float(sys.argv[3]) if len(sys.argv) > 3 else 300
    rec, I = run(S, design, tl, tag=sys.argv[1], verbose=20, export=(sys.argv[4] if len(sys.argv) > 4 else None)); print(json.dumps(rec))
