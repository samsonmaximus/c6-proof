# rwl3.py (L-QR round 3): word-level test of a tree that the engine found FEASIBLE in a region (a record of scan3.jsonl), at its feasible D.
#   D := the LP solution scaled to integers (line sum k, N = 6k) if k*mult <= KMAX, else the nearest integer matrix with line sum KMAX that
#   satisfies the hypotheses.  Then rwl.py (actual words): SAT = words realising the whole tree exist at this D and N (model brute-force checked).
#   Optional cert=PATH: also the tree of a certificate of the same region at the same D (expected UNSAT).
#   python3 rwl3.py TAG KMAX TMO [mult=M] [cert=PATH]            -> scratch rwl3.jsonl
import sys, json, os
import dq, rlist, rtree, rsum, rfeasD, rnear, rwl
tag = sys.argv[1]; kmax = int(sys.argv[2]); tmo = int(sys.argv[3]); mult = next((int(a[5:]) for a in sys.argv[4:] if a.startswith('mult=')), 1)
certp = next((a[5:] for a in sys.argv[4:] if a.startswith('cert=')), None)
r = [x for x in (json.loads(l) for l in open(rtree.SCR + 'scan3.jsonl')) if x['tag'] == tag and x['result'] == 'FEASIBLE'][-1]
idx = r['idx']; S = rlist.load('x')[idx]['S']; region = r['region']
if region == 'free': hyps = []
elif region.startswith('ord:'):
    o = [int(x) for x in region[4:]]; hyps = [({(o[i], o[i]): 1, (o[i + 1], o[i + 1]): -1}, 0) for i in range(len(o) - 1)]
else:
    sch, pr = region.split(':'); d, c2 = map(int, pr.split(',')); hyps = rsum.instance(S, None, d, c2, 'hand', sch)[3]
hyps = hyps + rtree.parse_hyps(r['xh'], S); I = dq.Inst(S, minagr=True, hyps=hyps)
for a, b, c, X in r['first']:
    p = I.add_cov(0, (a, b), c)
    if '_l2none' in tag or X is None: continue
    if X and X[0] == -1: l2 = [((g, g, g), c3) for g in X[1:] for c3 in range(6) if c3 != g]
    else: l2 = [((g, g, g), c3) for g in range(6) if g not in X and (g, g) in S for c3 in range(6) if c3 not in X and c3 != g]
    for sig, c3 in l2: I.add_cov(p, sig, c3)
I.finalize(); assert len(I.nodes) == r['nodes']
tmp = rtree.SCR + 'rwl3_%d.tmp' % os.getpid(); I.export(tmp, name='x'); J = json.load(open(tmp)); os.remove(tmp); J['cuts'] = []
Dd = r['D']; Ds, k, ok = rfeasD.intD(Dd, 60); exact = ok and k * mult <= kmax
if exact: D = [[x * mult for x in row] for row in Ds]; k *= mult
else:
    Dt = [[int(round(Dd.get('%d%d' % (a, b), 0) * kmax)) for b in range(6)] for a in range(6)]; j = max(range(6), key=lambda b: Dt[0][b]); Dt[0][j] += kmax - sum(Dt[0])
    D, dist = rnear.nearest(J, Dt); k = kmax
out = dict(tag=tag, idx=idx, region=region, first=r['first'], nodes=r['nodes'], k=k, N=6 * k, D=D, D_exact=exact, active_lp=len(r.get('active', [])))
res, words, rec = rwl.solve(J, D, tmo, tag='rwl3'); out['tree'] = dict(result=res, **rec)
if res == 'SAT':
    bad, ex = rwl.check_words(J, words); out['tree']['bruteforce'] = 'OK' if not bad else bad[:5]; out['tree']['existing_nodes'] = sum(ex.values())
    json.dump(dict(idx=idx, D=D, nodes=J['nodes'], words=[''.join(map(str, w)) for w in words]), open('words3/%s_N%d.json' % (tag, 6 * k), 'w'))
if certp:
    import rcert
    Jc = rcert.load(certp); Jc['cuts'] = []; out['cert'] = rcert.name(certp)
    assert {tuple(x) for x in Jc['S']} == set(S) and all(sum(x * D[a][b] for (a, b), x in co) >= ka * k for co, ka in Jc['hyps'])
    res2, words2, rec2 = rwl.solve(Jc, D, tmo, tag='rwl3'); out['cert_tree'] = dict(result=res2, **rec2)
open(rtree.SCR + 'rwl3.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out)[:900], flush=True)
