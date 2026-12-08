# stard.py (L-QD): one level-1 subtree of the star tree with D FIXED (hyps) or free.
#   python3 stard.py d c2 n1,n2,n3,n4,n5 [tl] [l2=hand|ggg] [centre=m]     (n = '-' : D free)
# With D fixed the 20 subtrees of the coupled star instance decouple, so the coupled instance is feasible at D iff
# every subtree is feasible at D.
import sys, time, json, pickle
import dq, starq
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/'
def sub(d, c2, n, l2='hand', centre=None, leaves=(1, 2, 3, 4, 5), minagr=True, extra=None):
    S = dq.star_S(leaves, centre is not None); hyps = []
    if n is not None:
        tot = sum(n) + (centre or 0)
        for l, x in zip(leaves, n): hyps.append(({(0, l): tot}, x))            # D(0,l) >= x/tot * lam
        if centre is not None: hyps.append(({(0, 0): tot}, centre))
    I = dq.Inst(S, minagr=minagr, hyps=hyps); p = I.add_cov(0, (d, d), c2)
    E = [g for g in range(1, 6) if g not in (d, c2)]
    for g in E:
        cs = [c for c in E if c != g] if l2 == 'hand' else [c for c in range(6) if c != g]
        for c3 in cs: I.add_cov(p, (g, g, g), c3)
    if extra: extra(I, p)
    I.finalize(); return I
if __name__ == '__main__':
    d, c2 = int(sys.argv[1]), int(sys.argv[2]); n = None if sys.argv[3] == '-' else tuple(map(int, sys.argv[3].split(',')))
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 300; l2 = 'hand'; centre = None
    leaves = (1, 2, 3, 4, 5)
    for a in sys.argv[5:]:
        if a.startswith('l2='): l2 = a[3:]
        if a.startswith('centre='): centre = int(a[7:])
        if a.startswith('leaves='): leaves = tuple(int(x) for x in a[7:])
    t0 = time.time(); I = sub(d, c2, n, l2, centre, leaves); res, it = I.run(tlimit=tl, verbose=0)
    rec = dict(d=d, c2=c2, n=n, centre=centre, l2=l2, leaves=leaves, result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, stat=I.stat, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE':
        m = I.model; rec['D'] = {'%d%d' % I.S[t]: round(v, 5) for t, v in m['sol'][0].items()}; rec['active'] = [I.nodes[x]['req'] for x in m['act'] if I.nodes[x]['trig']]
    print(json.dumps(rec), flush=True); open(SCR + 'stard.jsonl', 'a').write(json.dumps(rec) + '\n')
