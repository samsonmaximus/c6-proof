# starq2.py (L-QD): the FULL star tree with ORDER GUARDS (the case split on D is done by the SAT solver).
#   S = diag(1..5) u star(0; leaves) (+ centre).   Guarded facts: D(0,l) <= D(0,l') and D(l,0) <= D(l',0) for leaves l != l'.
#   level 1: p covers a (d,d)-row in colour c2, all d != c2 in 1..5;  level 2 (conditional): q covers a row of type (g,g,g)
#   in colour c3, for g, c3 in {1..5} - {d, c2}, g != c3.
#   python3 starq2.py NLEAVES tl [centre] [pairs=12,21,...]
import sys, time, json, itertools
import dq
def build(leaves, centre=False, pairs=None, minagr=True, l2='hand'):
    S = dq.star_S(leaves, centre); gh = []; gcl = []; idx = {}
    for side in (0, 1):
        for l, m in itertools.permutations(leaves, 2):
            a, b = ((0, l), (0, m)) if side == 0 else ((l, 0), (m, 0)); idx[(side, l, m)] = len(gh); gh.append(({b: 1, a: -1}, 0))     # D(a) <= D(b)
        for l, m in itertools.combinations(leaves, 2): gcl.append((idx[(side, l, m)], idx[(side, m, l)]))
    I = dq.Inst(S, minagr=minagr, ghyps=gh, gcl=gcl)
    for d in range(1, 6):
        for c2 in range(1, 6):
            if c2 == d or (pairs and (d, c2) not in pairs): continue
            n = I.add_cov(0, (d, d), c2); E = [g for g in range(1, 6) if g not in (d, c2)]
            for g in E:
                for c3 in (E if l2 == 'hand' else range(6)):
                    if c3 != g: I.add_cov(n, (g, g, g), c3)
    I.finalize(); return I
if __name__ == '__main__':
    nl = int(sys.argv[1]); tl = float(sys.argv[2]); centre = 'centre' in sys.argv; pairs = None
    for a in sys.argv[3:]:
        if a.startswith('pairs='): pairs = [(int(x[0]), int(x[1])) for x in a[6:].split(',')]
    t0 = time.time(); I = build(tuple(range(1, nl + 1)), centre, pairs)
    print('nodes', len(I.nodes), 'words', I.nw, 'clauses', len(I.cl), 'auts', len(I.auts()), 'guarded facts', len(I.ghyps), round(time.time() - t0, 1), flush=True)
    res, it = I.run(tlimit=tl, verbose=20); tag = 'starord%d%s%s' % (nl, 'c' if centre else '', ('_' + '_'.join('%d%d' % p for p in pairs)) if pairs else '')
    rec = dict(tag=tag, result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, nlp=I.nlp, stat=I.stat, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE':
        m = I.model; rec['D'] = {'%d%d' % I.S[t]: round(v, 5) for t, v in m['sol'][0].items()}; rec['active'] = [I.nodes[x]['req'] for x in m['act'] if I.nodes[x]['trig']]
    print(json.dumps(rec), flush=True); open('/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/starord.jsonl', 'a').write(json.dumps(rec) + '\n')
    if res == 'INFEASIBLE' and I.unverified == 0: print(I.export('certs/%s.json' % tag, name=tag))
