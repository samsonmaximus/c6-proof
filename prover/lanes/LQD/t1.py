# t1.py (L-QD): target 1, validation against L-QB's star.py results.
import sys, time, json
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQB')
import dq
def supp(name):
    import dlist
    k, D = dlist.DL[name]; return {(a, b) for a in range(6) for b in range(6) if D[a][b]}
def cells(S, which):
    if which == 'pairs': return [(a, a, c) for a in range(6) for c in range(6) if a < c and (a, a) in S]
    out = []
    for (a, b) in sorted(S):
        if which == 'diag' and a != b: continue
        if which == 'off' and a == b: continue
        out += [(a, b, c) for c in range(6) if c not in (a, b)]
    return out
def build(S, cl, minagr=True):
    I = dq.Inst(S, minagr=minagr)
    for (a, b, c) in cl: I.add_cov(0, (a, b), c)
    I.finalize(); return I
if __name__ == '__main__':
    name, which = sys.argv[1], sys.argv[2]; tl = float(sys.argv[3]) if len(sys.argv) > 3 else 600
    S = supp(name); cl = [tuple(map(int, which.split(',')))] if ',' in which else cells(S, which)
    t0 = time.time(); I = build(S, cl, 'nominagr' not in sys.argv); print('nodes', len(I.nodes), 'clauses', len(I.cl), 'auts', len(I.auts()), flush=True)
    res, it = I.run(tlimit=tl, verbose=10, sym='nosym' not in sys.argv)
    print(json.dumps(dict(name=name, which=which, result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, nlp=I.nlp, stat=I.stat, sec=round(time.time() - t0, 1))), flush=True)
    if res == 'INFEASIBLE' and 'export' in sys.argv: print(I.export('certs/%s_%s.json' % (name, which.replace(',', '')), name='%s %s' % (name, which)))
    if res == 'FEASIBLE':
        print('D', {I.S[t]: round(v, 4) for t, v in I.model['sol'][0].items()})
