# rgrowwl.py (L-QR round 2): is the GROWN tree realisable by words at the feasible D of its base tree?
#   1. base instance: level-1 cells (list) + hand level 2 (optional) + hypotheses (scheme pair d,c2 or none, plus extra);  engine -> FEASIBLE, D*.
#   2. one growth step exactly as rgrow.py (nodes for the types present in the LP solution, c3 outside the type).
#   3. D := D* scaled to integers (line sum k <= KMAX) or the nearest integer matrix in the region with line sum KMAX.
#   4. word level (rwl.py) at D: base tree and grown tree.  SAT models are checked against the CNF and brute-forced.
#   A SAT answer for the grown tree means: words realising the whole grown tree exist at this D and N, so no amount of engine time can
#   refute this tree at this D; the design (first word / node types) is wrong there.
#   python3 rgrowwl.py IDX 'a,b,c[;a,b,c]' d,c2|- 'extra hyps'|- KMAX TMO [l2=hand|none] [mult=M] [baseonly] [cert=PATH]
#   cert=PATH (round 2): at the feasible D of the base tree, word level for the base tree AND for the tree of the certificate PATH of the same region (expected UNSAT)
import sys, json, os, time
import dq, rlist, rtree, rsum, rfeasD, rnear, rwl
idx = int(sys.argv[1]); cells = [tuple(map(int, x.split(','))) for x in sys.argv[2].split(';')]; kmax = int(sys.argv[5]); tmo = int(sys.argv[6]); l2m = 'hand'; mult = 1
for a in sys.argv[7:]:
    if a.startswith('l2='): l2m = a[3:]
    if a.startswith('mult='): mult = int(a[5:])
e = rlist.load('all')[idx]; S = e['S']; m = e['miss'][0] if len(e['miss']) == 1 else None; hyps = []
if sys.argv[3] != '-':
    d, c2 = map(int, sys.argv[3].split(',')); hyps = rsum.instance(S, m, d, c2, 'hand', 'diag')[3]
hyps = hyps + rtree.parse_hyps(sys.argv[4], S)
def build(l2):
    I = dq.Inst(S, minagr=True, hyps=hyps); ps = [I.add_cov(0, (a, b), c) for a, b, c in cells]
    for i, p in enumerate(ps):
        for sig, c3 in l2[i]: I.add_cov(p, sig, c3)
    I.finalize(); return I, ps
def asJ(I):
    tmp = rtree.SCR + 'rgrowwl_%d.tmp' % os.getpid(); I.export(tmp, name='x'); J = json.load(open(tmp)); os.remove(tmp); J['cuts'] = []; return J
l2 = {i: rtree.l2_default(S, (a, b), c, l2m) for i, (a, b, c) in enumerate(cells)}
I, ps = build(l2); res, it = I.run(tlimit=300); out = dict(idx=idx, cells=cells, pair=sys.argv[3], xh=sys.argv[4], base=res, base_nodes=len(I.nodes))
if res == 'FEASIBLE':
    sol = I.model['sol']; Dd = {'%d%d' % I.S[t]: v for t, v in sol[0].items()}; Jb = asJ(I)
    out['Dstar'] = {k: round(v, 5) for k, v in Dd.items()}; out['active'] = [I.nodes[x]['req'] for x in I.model['act'] if I.nodes[x]['trig']]
    for i, p in enumerate(ps):
        have = set(l2[i])
        for v, sig in sorted(((v, tuple(int(x) for x in I.T[p][t])) for t, v in sol.get(p, {}).items()), reverse=True):
            for c3 in range(6):
                if c3 not in sig and (sig, c3) not in have: l2[i].append((sig, c3)); have.add((sig, c3))
    I2, _ = build(l2); Jg = asJ(I2); out['grown_nodes'] = len(I2.nodes)
    Ds, k, ok = rfeasD.intD(Dd, 60); exact = ok and k * mult <= kmax
    if exact: D = [[x * mult for x in r] for r in Ds]; k *= mult
    else:
        Dt = [[int(round(Dd.get('%d%d' % (a, b), 0) * kmax)) for b in range(6)] for a in range(6)]; j = max(range(6), key=lambda b: Dt[0][b]); Dt[0][j] += kmax - sum(Dt[0])
        D, dist = rnear.nearest(Jb, Dt); k = kmax
    out.update(k=k, N=6 * k, D=D, D_exact=exact)
    certp = next((a[5:] for a in sys.argv[7:] if a.startswith('cert=')), None)          # cert=PATH: instead of the grown tree, the tree of a certificate (same region) at the same D
    if certp:
        import rcert
        Jc = rcert.load(certp); Jc['cuts'] = []; out['cert'] = rcert.name(certp); out['cert_nodes'] = len(Jc['nodes'])
        assert {tuple(x) for x in Jc['S']} == set(S) and all(sum(x * D[a][b] for (a, b), x in co) >= ka * k for co, ka in Jc['hyps']), 'D must satisfy the hypotheses of the certificate'
    for name, J in ((('base_tree', Jb),) if 'baseonly' in sys.argv else (('base_tree', Jb), ('cert_tree', Jc)) if certp else (('base_tree', Jb), ('grown_tree', Jg))):
        r, words, rec = rwl.solve(J, D, tmo, tag='rgwl'); out[name] = dict(result=r, **rec)
        if r == 'SAT':
            bad, ex = rwl.check_words(J, words); out[name]['bruteforce'] = 'OK' if not bad else bad[:5]; out[name]['existing_nodes'] = sum(ex.values())
            if name == 'grown_tree' or 'baseonly' in sys.argv: json.dump(dict(idx=idx, D=D, nodes=J['nodes'], words=[''.join(map(str, w)) for w in words]), open('words_r%d_%s_N%d.json' % (idx, '_'.join('%d%d%d' % c for c in cells), 6 * k), 'w'))
open(rtree.SCR + 'rgrowwl.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out)[:1400], flush=True)
