# starcase.py (L-QD): one star subtree (d,c2) with general linear ORDER/RATIO hypotheses on the leaf masses n_l = D(0,l).
#   python3 starcase.py d c2 LEAVES centre|nocentre TL 'a*X>=b*Y ...'      meaning a*n_X >= b*n_Y  (each also for D(.,0))
import sys, time, json
import dq
def build(d, c2, leaves, centre, spec, minagr=True):
    S = dq.star_S(leaves, centre); hyps = []
    for term in spec.split():
        l, r = term.split('>='); a, X = map(int, l.split('*')); b, Y = map(int, r.split('*'))
        hyps.append(({(0, X): a, (0, Y): -b}, 0)); hyps.append(({(X, 0): a, (Y, 0): -b}, 0))
    I = dq.Inst(S, minagr=minagr, hyps=hyps); p = I.add_cov(0, (d, d), c2); E = [g for g in range(1, 6) if g not in (d, c2)]
    for g in E:
        for c3 in E:
            if c3 != g: I.add_cov(p, (g, g, g), c3)
    I.finalize(); return I
if __name__ == '__main__':
    d, c2 = int(sys.argv[1]), int(sys.argv[2]); leaves = tuple(int(x) for x in sys.argv[3]); centre = sys.argv[4] == 'centre'; tl = float(sys.argv[5]); spec = sys.argv[6]
    t0 = time.time(); I = build(d, c2, leaves, centre, spec); res, it = I.run(tlimit=tl)
    tag = 'starcase_%d%d_%s%s_%s' % (d, c2, ''.join(map(str, leaves)), 'c' if centre else '', spec.replace(' ', '_').replace('*', 'x').replace('>=', 'ge'))
    rec = dict(tag=tag, spec=spec, auts=len(I.auts()), result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, stat=I.stat, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE': rec['D'] = {'%d%d' % I.S[t]: round(v, 5) for t, v in I.model['sol'][0].items()}
    if res == 'INFEASIBLE' and I.unverified == 0: rec['cert'] = I.export('certs/%s.json' % tag, name=tag)
    print(json.dumps(rec), flush=True); open('/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/starcase.jsonl', 'a').write(json.dumps(rec) + '\n')
