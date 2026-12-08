# starlem.py (L-QD): the SUBTREE LEMMA for star supports.
#   S = diag(1..5) u star(0; leaves) (+ (0,0) if centre).   Hypotheses on D:  D(0,g) >= D(0,d) and D(0,g) >= D(0,c2) for g in E
#   (E = the leaves other than d, c2).   Tree: p covers a (d,d)-row in colour c2;  for g in E and c3 in E - {g}: q covers a
#   row of (u,v,p)-type (g,g,g) in colour c3 (conditional on the presence of (g,g,g)).
#   python3 starlem.py d c2 [tl] [centre] [leaves=12345] [hyp=both|d|c2|none] [l2=hand|ggg] [vcol]
import sys, time, json
import dq
def build(d, c2, leaves=(1, 2, 3, 4, 5), centre=False, hyp='both', l2='hand', minagr=True, vcol=False):
    S = dq.star_S(leaves, centre); E = [g for g in leaves if g not in (d, c2)]; hyps = []
    for g in E:
        if hyp in ('both', 'd'): hyps.append(({(0, g): 1, (0, d): -1}, 0))
        if hyp in ('both', 'c2'): hyps.append(({(0, g): 1, (0, c2): -1}, 0))
        if vcol:                                        # centre present: the column profile D(l,0) need not equal the row profile
            if hyp in ('both', 'd'): hyps.append(({(g, 0): 1, (d, 0): -1}, 0))
            if hyp in ('both', 'c2'): hyps.append(({(g, 0): 1, (c2, 0): -1}, 0))
    I = dq.Inst(S, minagr=minagr, hyps=hyps); p = I.add_cov(0, (d, d), c2)
    E5 = [g for g in range(1, 6) if g not in (d, c2)]
    for g in E5:
        cs = [c for c in E5 if c != g] if l2 == 'hand' else [c for c in range(6) if c != g]
        for c3 in cs: I.add_cov(p, (g, g, g), c3)
    I.finalize(); return I
if __name__ == '__main__':
    d, c2 = int(sys.argv[1]), int(sys.argv[2]); tl = float(sys.argv[3]) if len(sys.argv) > 3 else 600
    kw = dict(centre='centre' in sys.argv, vcol='vcol' in sys.argv)
    for a in sys.argv[4:]:
        if a.startswith('leaves='): kw['leaves'] = tuple(int(x) for x in a[7:])
        if a.startswith('hyp='): kw['hyp'] = a[4:]
        if a.startswith('l2='): kw['l2'] = a[3:]
    t0 = time.time(); I = build(d, c2, **kw); res, it = I.run(tlimit=tl, verbose=100)
    tag = 'starlem_%d%d_%s%s_%s_%s%s' % (d, c2, ''.join(map(str, kw.get('leaves', (1, 2, 3, 4, 5)))), 'c' if kw['centre'] else '', kw.get('hyp', 'both'), kw.get('l2', 'hand'), '_vcol' if kw['vcol'] else '')
    rec = dict(tag=tag, result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, nlp=I.nlp, stat=I.stat, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE':
        m = I.model; rec['D'] = {'%d%d' % I.S[t]: round(v, 5) for t, v in m['sol'][0].items()}; rec['active'] = [I.nodes[x]['req'] for x in m['act'] if I.nodes[x]['trig']]
    print(json.dumps(rec), flush=True)
    open('/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/starlem.jsonl', 'a').write(json.dumps(rec) + '\n')
    if res == 'INFEASIBLE': print(I.export('certs/%s.json' % tag, name=tag))
