# rtree.py (L-QR): two-level trees for an arbitrary support, with linear hypotheses on D.
#   level 1: p covers a row of (u,v)-type (a,b) in colour c.
#   level 2: for each (sigma, c3) in l2: IF a row of (u,v,p)-type sigma exists, q covers one such row in colour c3.
#   hyps: list of (coef dict {cell: int}, 0) meaning sum coef*D >= 0.
#   python3 rtree.py IDX a,b,c L2MODE HYPSPEC tl [export]
#     L2MODE  hand : types (g,g,g), g a diagonal colour outside {a,b,c,m} (m = missing diagonal colours), c3 in the colours outside {a,b,c,g} minus m
#             ggg  : same types, c3 any colour != g
#             none : no level 2
#     HYPSPEC '-' or ';'-separated comparisons  'xy<=zw'  (D(x,y) <= D(z,w))  or 'xy+..<=zw+..'
import sys, time, json, itertools
import dq, rlist
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/'
C = range(6)
def stab(S):
    """all (pi, sw) with image of S = S."""
    S = set(S); out = []
    for pi in itertools.permutations(C):
        for sw in (0, 1):
            if {((pi[b], pi[a]) if sw else (pi[a], pi[b])) for a, b in S} == S: out.append((pi, sw))
    return out
def parse_hyps(spec, S):
    hyps = []
    if spec in ('-', ''): return hyps
    for h in spec.split(';'):
        l, r = h.split('<='); co = {}
        for side, sg in ((l, -1), (r, 1)):
            for t in side.split('+'):
                t = t.strip()
                if t == '0' or not t: continue
                s = (int(t[0]), int(t[1])); assert s in S, s; co[s] = co.get(s, 0) + sg
        co = {k: v for k, v in co.items() if v}
        if co: hyps.append((co, 0))
    return hyps
def l2_default(S, cell, c, mode='hand'):
    a, b = cell; miss = [x for x in C if (x, x) not in S]; out = []
    if mode == 'none': return out
    base = [g for g in C if g not in (a, b, c) and g not in miss]
    for g in base:
        if (g, g) not in S: continue
        cs = [x for x in base if x != g] if mode == 'hand' else [x for x in C if x != g]
        for c3 in cs: out.append(((g, g, g), c3))
    return out
def build(S, cell, c, l2, hyps=(), minagr=True):
    I = dq.Inst(S, minagr=minagr, hyps=hyps); p = I.add_cov(0, cell, c)
    for sig, c3 in l2: I.add_cov(p, sig, c3)
    I.finalize(); return I
def run(S, cell, c, l2, hyps, tl, tag, export=None, verbose=0, log=SCR + 'rtree.jsonl'):
    t0 = time.time(); I = build(S, cell, c, l2, hyps); res, it = I.run(tlimit=tl, verbose=verbose)
    rec = dict(tag=tag, cell=list(cell), c=c, l2=[[list(s), x] for s, x in l2], hyps=[[[[list(k), v] for k, v in co.items()], ka] for co, ka in hyps], nodes=len(I.nodes), auts=len(I.auts()),
               result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, nlp=I.nlp, stat=I.stat, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE':
        m = I.model; rec['D'] = {'%d%d' % I.S[t]: round(v, 5) for t, v in m['sol'][0].items()}; rec['active'] = [I.nodes[x]['req'] for x in m['act'] if I.nodes[x]['trig']]
    if res == 'INFEASIBLE' and export and I.unverified == 0:
        import rcert, os
        tmp = SCR + os.path.basename(export) + '.tmp'; I.export(tmp, name=tag); rcert.store(tmp, export); rec['cert'] = export
    if log: open(log, 'a').write(json.dumps(rec) + '\n')
    return rec, I
if __name__ == '__main__':
    idx = int(sys.argv[1]); a, b, c = map(int, sys.argv[2].split(',')); mode = sys.argv[3]; S = rlist.load('all')[idx]['S']
    hyps = parse_hyps(sys.argv[4], S); tl = float(sys.argv[5]); l2 = l2_default(S, (a, b), c, mode)
    tag = 'r%d_%d%d%d_%s_%s' % (idx, a, b, c, mode, sys.argv[4].replace('<=', 'le').replace(';', '_').replace('+', 'p'))
    rec, I = run(S, (a, b), c, l2, hyps, tl, tag, export=('certs/%s.json' % tag) if len(sys.argv) > 6 else None, verbose=200)
    rec.pop('l2'); print(json.dumps(rec), flush=True)
