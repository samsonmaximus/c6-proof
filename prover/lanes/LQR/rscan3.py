# rscan3.py (L-QR round 3): scan of first words inside a region, for any support of rlist.load('x') (class (b) included).
#   An instance = (hypotheses of the region, tree).  Tree: level 1 = one or two first words; a first word (a,b,c | X) is
#       "p covers a row of (u,v)-type (a,b) in colour c"   with the conditional words below it:
#       for g outside X with (g,g) in S and c3 outside X + {g}:  IF a row of (u,v,p)-type (g,g,g) exists, q covers one such row in colour c3.
#       Default X = {a,b,c}  (for a = b this is the hand tree T(a,c): 12 conditional words on a full diagonal; for a != b: 6 words).
#   REGION:  act:d,c2   D(d,d), D(c2,c2) >= D(g,g) for the other ACTIVE colours g (active = not pinned)
#            diag:d,c2  the same over all diagonal colours (rounds 1-2)
#            ord:wxyz   D(w,w) >= D(x,x) >= D(y,y) >= D(z,z)   (a chain; any colours)
#            free       no hypothesis
#   python3 rscan3.py IDX REGION CAP [xh='01<=11;..'] [fam=diag|off|off12|cen|pin|pin1|gc|gac|full|offgc|L1|L2g|L2c|L2pin|L2o|L2x|L2f|L1T|all] [firsts=ab>c,ab>c/X,ab>c+de>f ...] [sym] [first] [export] [resume] [l2=hand|none]
#     fam=diag : all (a,a,c), c != a          fam=off : all (a,b,c), (a,b) in S, a != b, c outside {a,b}, X = {a,b,c}
#     fam=off12: the same first words with X = {a,c} and X = {b,c} (12 conditional words)
#     firsts=  : explicit list; '11>2' = (1,1,2);  '03>4/04' = (0,3,4) with X = {0,4};  '11>2+00>3' = two first words in one tree
#     sym      : one first word per orbit of the subgroup of Stab(S) that maps the hypothesis set to itself
#     CAP      : total engine seconds per tree; with `resume` an UNKNOWN run is checkpointed (its cuts) and continued by a later call with a larger CAP
#     first    : stop at the first INFEASIBLE tree;  export: write the certificate (certs/b<IDX>_...)
#   Log: scratch scan3.jsonl.  FEASIBLE / UNKNOWN are answers of the engine about one tree in one region.
import sys, json, itertools, os, pickle, time
import dq, rlist, rtree, rsum
idx = int(sys.argv[1]); region = sys.argv[2]; cap = float(sys.argv[3]); opt = sys.argv[4:]
def val(k, dflt=None): return next((a[len(k) + 1:] for a in opt if a.startswith(k + '=')), dflt)
e = rlist.load('x')[idx]; S = e['S']; m = e['miss'][0] if len(e['miss']) == 1 else None; xh = val('xh', '-'); fam = val('fam', 'diag'); l2mode = val('l2', 'hand')
if region == 'free': hyps = []
elif region.startswith('ord:'):
    o = [int(x) for x in region[4:]]; hyps = [({(o[i], o[i]): 1, (o[i + 1], o[i + 1]): -1}, 0) for i in range(len(o) - 1)]
else:
    sch, pr = region.split(':'); d, c2 = map(int, pr.split(',')); hyps = rsum.instance(S, m, d, c2, 'hand', sch)[3]
hyps = hyps + rtree.parse_hyps(xh, S)
def l2of(a, b, c, X):
    if l2mode == 'none' or X is None: return []
    if X and X[0] == -1: return [((g, g, g), c3) for g in X[1:] for c3 in range(6) if c3 != g]       # X = (-1, g1, g2, ..): conditional words on the rows of A_g1, A_g2, .. only, every colour c3 != g
    return [((g, g, g), c3) for g in range(6) if g not in X and (g, g) in S for c3 in range(6) if c3 not in X and c3 != g]
def parse(sp):
    out = []
    for w in sp.split('+'):
        w, _, x = w.partition('/'); ab, c = w.split('>'); a, b, c = int(ab[0]), int(ab[1]), int(c); out.append((a, b, c, tuple(sorted(int(t) for t in x)) if x else tuple(sorted({a, b, c}))))
    return tuple(out)
NAME = {}
if val('firsts'): trees = [parse(sp) for sp in val('firsts').split(',')]
else:
    trees = []
    if fam in ('diag', 'all'): trees += [((a, a, c, tuple(sorted({a, c}))),) for a in range(6) if (a, a) in S for c in range(6) if c != a]
    if fam in ('off', 'all'): trees += [((a, b, c, tuple(sorted({a, b, c}))),) for (a, b) in sorted(S) if a != b for c in range(6) if c not in (a, b)]
    if fam in ('off12', 'all'): trees += [((a, b, c, tuple(sorted({x, c}))),) for (a, b) in sorted(S) if a != b for c in range(6) if c not in (a, b) for x in (a, b)]
    L1 = tuple((a, b, c, None) for (a, b) in sorted(S) for c in range(6) if c not in (a, b))          # every first word, no conditional words (L-QD's design L1)
    if fam == 'L1': trees.append(L1); NAME[L1] = 'L1'
    if fam == 'L2g':            # L1 with the 12 conditional words under EVERY diagonal first word (L-QD's design L2g): the union of all hand trees in one instance
        t = tuple((a, b, c, tuple(sorted({a, c})) if a == b else None) for a, b, c, X in L1); trees.append(t); NAME[t] = 'L2g'
    if fam == 'L2x':            # L2g plus the 6 conditional words (X = {a,b,c}) under every off-diagonal first word
        t = tuple((a, b, c, tuple(sorted({a, b, c}))) for a, b, c, X in L1); trees.append(t); NAME[t] = 'L2x'
    if fam == 'L2f':            # L1 with ALL 30 conditional words (g,g,g)->c3, c3 != g, under every diagonal first word (X empty)
        t = tuple((a, b, c, () if a == b else None) for a, b, c, X in L1); trees.append(t); NAME[t] = 'L2f'
    if fam == 'L2c':            # L1 with the T^c words (rows of A_c, 5 words) under every diagonal first word (a,a)->c
        t = tuple((a, b, c, (-1, c) if a == b else None) for a, b, c, X in L1); trees.append(t); NAME[t] = 'L2c'
    if fam == 'L2pin':          # L1 with the T^pin words (rows of the pinned colours) under every diagonal first word
        Pn = tuple(rlist.pinned(S)); assert Pn; t = tuple((a, b, c, (-1,) + Pn if a == b else None) for a, b, c, X in L1); trees.append(t); NAME[t] = 'L2pin'
    if fam == 'L2o':            # L1 with the two T° words (pinned colours g, h: (g,g,g)->h and (h,h,h)->g) under every diagonal first word
        Pn = rlist.pinned(S); assert len(Pn) >= 2; Xn = tuple(g for g in range(6) if g not in Pn); t = tuple((a, b, c, Xn if a == b else None) for a, b, c, X in L1); trees.append(t); NAME[t] = 'L2o'
    if fam == 'L1T':            # L1 with the conditional words under ONE diagonal first word (a,a)->c, for every (a,c)
        for a0 in range(6):
            for c0 in range(6):
                if c0 != a0: t = tuple((a, b, c, tuple(sorted({a, c})) if (a, b, c) == (a0, a0, c0) else None) for a, b, c, X in L1); trees.append(t); NAME[t] = 'L1T%d%d' % (a0, c0)
    if fam == 'pin':            # L-QT's 4-node trees: (a,a,c) with conditional words only on the pinned colours (X = the non-pinned colours); needs two pinned colours
        P = rlist.pinned(S); assert len(P) >= 2; Xn = tuple(g for g in range(6) if g not in P); trees += [((a, a, c, Xn),) for a in range(6) for c in range(6) if c != a]
    if fam == 'pin1':           # (a,a,c) with conditional words on the pinned colours only, in every colour: 5 words per pinned colour
        P = rlist.pinned(S); assert len(P) >= 1; trees += [((a, a, c, (-1,) + tuple(P)),) for a in range(6) for c in range(6) if c != a]
    if fam == 'gc':             # (a,a)->c with conditional words on the rows of A_c only (the colour p uses on the covered row), every colour c3 != c: 5 words, 7 nodes
        trees += [((a, a, c, (-1, c)),) for a in range(6) for c in range(6) if c != a]
    if fam == 'gac':            # the same on the rows of A_a and A_c: 10 words
        trees += [((a, a, c, (-1, a, c)),) for a in range(6) for c in range(6) if c != a]
    if fam == 'full':           # (a,a)->c with ALL conditional words (g,g,g)->c3, c3 != g (X empty): 30 words, 32 nodes
        trees += [((a, a, c, ()),) for a in range(6) for c in range(6) if c != a]
    if fam == 'offgc':          # off-diagonal first word (a,b)->c with conditional words on the rows of A_c
        trees += [((a, b, c, (-1, c)),) for (a, b) in sorted(S) if a != b for c in range(6) if c not in (a, b)]
    if fam == 'cen':            # first words on the rows of the diagonal cell with the most off-diagonal neighbours (the centre of a star), every colour
        z = max(range(6), key=lambda g: sum(1 for (a, b) in S if a != b and g in (a, b))); trees += [((z, z, c, tuple(sorted({z, c}))),) for c in range(6) if c != z]
if l2mode == 'none':             # X is irrelevant without conditional words: one tree per (a,b,c)
    seen0 = set(); trees = [t if t in NAME else tuple((a, b, c, tuple(sorted({a, b, c}))) for a, b, c, X in t) for t in trees]; trees = [t for t in trees if not (t in seen0 or seen0.add(t))]
if 'sym' in opt:
    H = {(frozenset(co.items()), ka) for co, ka in hyps}
    def img(co, g): pi, sw = g; return frozenset((((pi[b], pi[a]) if sw else (pi[a], pi[b])), x) for (a, b), x in co)
    G = [g for g in rtree.stab(S) if {(img(co, g), ka) for co, ka in H} == H]
    def timg(t, g):
        pi, sw = g; return tuple(sorted(((pi[b], pi[a]) if sw else (pi[a], pi[b])) + (pi[c], tuple(sorted(pi[x] if x >= 0 else -1 for x in X)) if X is not None else (-9,)) for a, b, c, X in t))
    seen = set(); keep = []
    for t in trees:
        k = min(timg(t, g) for g in G)
        if k not in seen: seen.add(k); keep.append(t)
    print('sym: %d first words -> %d orbits under %d elements' % (len(trees), len(keep), len(G)), flush=True); trees = keep
def tname(t): return NAME[t] if t in NAME else '+'.join('%d%dc%d%s' % (a, b, c, '' if X == tuple(sorted({a, b, c})) else ('g' + ''.join(map(str, X[1:])) if X and X[0] == -1 else 'x' + ''.join(map(str, X)))) for a, b, c, X in t)
rtag = region.replace(':', '').replace(',', '') + (('_' + xh.replace('<=', 'le').replace(';', '_').replace('+', 'p')) if xh != '-' else '') + ('_l2none' if l2mode == 'none' else '')
LOG = rtree.SCR + 'scan3.jsonl'; ST = rtree.SCR + 's3/'; os.makedirs(ST, exist_ok=True); done = {}
if os.path.exists(LOG):
    for l in open(LOG):
        r = json.loads(l); done[r['tag']] = r
for t in trees:
    tag = 'b%d_%s_%s' % (idx, rtag, tname(t)); pr = done.get(tag)
    if pr and (pr['result'] in ('FEASIBLE', 'INFEASIBLE') or pr.get('total_sec', 0) >= cap - 1):
        if pr['result'] == 'INFEASIBLE' and 'first' in opt: break
        continue
    t0 = time.time(); I = dq.Inst(S, minagr=True, hyps=hyps)
    for a, b, c, X in t:
        p = I.add_cov(0, (a, b), c)
        for sig, c3 in l2of(a, b, c, X): I.add_cov(p, sig, c3)
    I.finalize(); spent = 0.0; sf = ST + tag + '.pkl'
    if 'resume' in opt and os.path.exists(sf):
        st = pickle.load(open(sf, 'rb')); spent = st['sec']
        for rec, sy in st['cuts'][I.nstatic:]:
            cc = I.cut_clause(rec); assert cc is not None; I.add_cut(rec, cc, sym=sy)
    try: res, it = I.run(tlimit=max(5.0, cap - spent))
    except Exception as ex: res, it = 'ERROR ' + repr(ex)[:80], 0
    sec = round(time.time() - t0, 1); out = dict(tag=tag, idx=idx, region=region, xh=xh, first=[[a, b, c, list(X) if X is not None else None] for a, b, c, X in t], nodes=len(I.nodes), result=res, sec=sec, total_sec=round(spent + sec, 1), cuts=len(I.cuts), unverified=I.unverified)
    if res == 'FEASIBLE':
        mdl = I.model; out['D'] = {'%d%d' % I.S[k]: round(v, 5) for k, v in mdl['sol'][0].items()}; out['active'] = [I.nodes[x]['req'] for x in mdl['act'] if I.nodes[x]['trig']]
    if res == 'UNKNOWN' and 'resume' in opt and I.unverified == 0: pickle.dump(dict(cuts=I.cuts, sec=spent + sec), open(sf, 'wb'))
    if res == 'INFEASIBLE' and 'export' in opt and I.unverified == 0:
        import rcert
        tmp = rtree.SCR + tag + '.json.tmp'; I.export(tmp, name=tag); rcert.store(tmp, 'certs/%s.json' % tag); out['cert'] = 'certs/%s.json' % tag
        if os.path.exists(sf): os.remove(sf)
    open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('D', 'active')})[:260], flush=True)
    if res == 'INFEASIBLE' and 'first' in opt: break
