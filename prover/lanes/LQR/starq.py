# starq.py (L-QD): the coupled tree for star supports.
#   S = diag(1..5) u {(0,l),(l,0): l in leaves} (+ (0,0) if centre)
#   level 1: p covers a (d,d)-row in colour c2            (d, c2 leaves... see `l1`)
#   level 2: q covers a row of (u,v,p)-type (g,g,g) in colour c3, conditional on the presence of (g,g,g)
import sys, time, json, itertools
import dq
def build(leaves=(1, 2, 3, 4, 5), centre=False, l1='hand', l2='hand', minagr=True, only=None):
    S = dq.star_S(leaves, centre); I = dq.Inst(S, minagr=minagr); L1 = {}
    if l1 == 'hand': cells = [(d, d, c2) for d in range(1, 6) for c2 in range(1, 6) if c2 != d]
    elif l1 == 'diag': cells = [(a, a, c) for (a, b) in sorted(S) if a == b for c in range(6) if c != a]
    elif l1 == 'all': cells = [(a, b, c) for (a, b) in sorted(S) for c in range(6) if c not in (a, b)]
    else: cells = l1
    if only: cells = [c for c in cells if c in only]
    for (a, b, c) in cells:
        n = I.add_cov(0, (a, b), c); L1[(a, b, c)] = n
        if l2 == 'hand' and a == b:
            E = [g for g in range(1, 6) if g not in (a, c)]
            for g in E:
                for c3 in E:
                    if c3 != g: I.add_cov(n, (g, g, g), c3)
        elif l2 == 'ggg':          # every (g,g,g), every other colour
            for g in range(6):
                if (g, g) in S and g not in (a, b, c):
                    for c3 in range(6):
                        if c3 != g: I.add_cov(n, (g, g, g), c3)
        elif callable(l2): l2(I, n, (a, b, c))
    I.finalize(); return I, L1
if __name__ == '__main__':
    nl = int(sys.argv[1]); centre = 'centre' in sys.argv; tl = float(sys.argv[2]); l1 = sys.argv[3] if len(sys.argv) > 3 else 'hand'; l2 = sys.argv[4] if len(sys.argv) > 4 else 'hand'
    t0 = time.time(); I, L1 = build(tuple(range(1, nl + 1)), centre, l1, l2, 'nominagr' not in sys.argv)
    print('nodes', len(I.nodes), 'words', I.nw, 'clauses', len(I.cl), 'auts', len(I.auts()), round(time.time() - t0, 1), flush=True)
    res, it = I.run(tlimit=tl, verbose=5, trig_phase='trigtrue' in sys.argv)
    tag = 'star%d%s_%s_%s' % (nl, 'c' if centre else '', l1, l2)
    print(json.dumps(dict(tag=tag, result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, nlp=I.nlp, stat=I.stat, sec=round(time.time() - t0, 1))), flush=True)
    if res == 'INFEASIBLE': print(I.export('certs/%s.json' % tag, name=tag))
    if res == 'FEASIBLE':
        import pickle
        m = I.model; D = {I.S[t]: round(v, 5) for t, v in m['sol'][0].items()}; print('D', D)
        print('active', [(n, I.nodes[n]['req']) for n in m['act'] if I.nodes[n]['trig']])
        pickle.dump(dict(S=I.S, nodes=I.nodes, act=m['act'], sol=m['sol'], Gt=m['Gt'], ok={n: m['ok'][n] for n in m['act']}), open('/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/%s_model.pkl' % tag, 'wb'))
