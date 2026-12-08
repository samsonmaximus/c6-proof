#!/usr/bin/env python3
"""cov_list.py — the region covers of the 5 + 12 single supports of class (b) left by lane
L-LEAN-RD (`coverSampleMasks`, `coverFiniteMasks` of `Erdos811/Cert/RowDichSingles/All.lean`),
lane L-LEAN-COV.  Nothing here is trusted: the Lean checker re-reads the files and re-checks the
cover (`Erdos811.Cover.coverOk`).

For every class: the closure of record (`prover/lanes/LAUD/named_closures.json`, cross-checked
with `LQT/ns_reg_closed.json`, `LQT/sf_closed.json`), the md5 of every file against the record,
the grouping of the files into regions (row-dichotomy pairs (C1)/(C2), single instances without
mixed rows, six averaging files), the parameters of each region, and a Python mirror of
`coverOk` (orders of the diagonal x stabiliser x regions) on the context of the cover (the
threshold `-50 t >= -102 lam` for the 5 sample classes; for 8494 a tree of splits on the cell
(1,3)).  Output: `prover/lanes/LLEANCOV/covers.json`.

  cov_list.py            write covers.json and print the cover verdicts
  cov_list.py --neg      also run the negative controls (drop each region in turn)
"""
import json, os, hashlib, sys, itertools, re
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
W = os.path.join(L, '..')
LANES = os.path.join(W, 'prover', 'lanes')
OUT = os.path.join(LANES, 'LLEANCOV', 'covers.json')

smp = {int(l.split()[0]): int(l.split()[1]) for l in open(os.path.join(L, 'data', 'census', 'singles_sample.txt')) if l.strip()}
fin = {int(l.split()[0]): int(l.split()[1]) for l in open(os.path.join(L, 'data', 'census', 'singles_finite.txt')) if l.strip()}
allrd = open(os.path.join(L, 'Erdos811', 'Cert', 'RowDichSingles', 'All.lean')).read()
covS = [int(x) for x in re.search(r'def coverSampleMasks : List Nat := \[([^\]]*)\]', allrd).group(1).split(',')]
covF = [int(x) for x in re.search(r'def coverFiniteMasks : List Nat := \[([^\]]*)\]', allrd).group(1).split(',')]
SAMPLE = [5103, 47639, 47640, 47651, 49934]
FINITE = [1, 2, 3, 11, 12, 23, 8493, 8494, 47638, 47645, 54549, 250988]
assert sorted(smp[c] for c in SAMPLE) == sorted(covS)
assert sorted(fin[c] for c in FINITE) == sorted(covF)
mask = lambda S: sum(1 << (6 * a + b) for a, b in S)


def md5(p):
    return hashlib.md5(open(p, 'rb').read()).hexdigest()


THR = [[[[i, i], -50] for i in range(6)], -102]          # -50 t >= -102 lam (t <= 2.04 lam)


def hkey(h):
    return json.dumps(h)


# ------------------------------------------------------------------ the closures of record
NC = json.load(open(os.path.join(LANES, 'LAUD', 'named_closures.json')))['closure_files']
nsr = json.load(open(os.path.join(LANES, 'LQT', 'ns_reg_closed.json')))
sfc = json.load(open(os.path.join(LANES, 'LQT', 'sf_closed.json')))


def closure(cls):
    cl = NC[str(cls)]
    if cls == 11:   # the hypothesis-free certificate (found by L-AUD through the field S)
        (c,) = [c for c in cl if 'hypothesis-free' in c['source']]
    else:
        (c,) = [c for c in cl if c['source'].startswith('LQR') or c['source'].startswith('LQT')]
    return c


def record_md5s(cls):
    """md5 of the files as listed in the LQT records (ns_reg_closed / sf_closed), for a cross-check."""
    out = {}
    if 'c%d' % cls in nsr['closed']:
        for r in nsr['closed']['c%d' % cls]:
            out[r['C1']] = r['C1_md5']; out[r['C2']] = r['C2_md5']
    if 'c%d' % cls in sfc:
        for o in sfc['c%d' % cls]['lo']['orbits']:
            if 'C1' in o:
                out[o['C1']] = o['C1_md5']; out[o['C2']] = o['C2_md5']
            else:
                for f, h in zip(o['files'], o['md5']):
                    out[f] = h
    return out


def parse_pair(J1, J2, f1, f2):
    n2 = J2['nodes']
    assert len(n2) == 2 and n2[1]['words'] == [0, 1, 2] and n2[1]['parents'] == [0] and n2[1]['new'] == [2] and n2[1]['trig'] is None
    T = tuple(n2[1]['req'][:2]); c = n2[1]['req'][2]
    assert len(J2['mrows']) == 1 and J2['mrows'][0]['node'] == 1 and J2['mrows'][0]['dco'] == []
    (tco,) = [J2['mrows'][0]['tco']]
    assert len(tco) == 1 and tco[0][1] == -1
    Z = tuple(tco[0][0][:2]); r = tco[0][0][2]
    n1 = J1['nodes']
    assert n1[1]['words'] == [0, 1, 2] and n1[1]['parents'] == [0] and n1[1]['new'] == [2] and n1[1]['trig'] is None
    assert tuple(n1[1]['req'][:2]) == Z
    a = n1[1]['req'][2]
    assert len(J1['mrows']) == 1 and J1['mrows'][0]['node'] == 1 and J1['mrows'][0]['dco'] == []
    F = [t for t, co in J1['mrows'][0]['tco']]
    assert all(co == -1 for t, co in J1['mrows'][0]['tco'])
    m1 = re.search(r'_C1_z(\d)(\d)a(\d)_', f1)
    m2 = re.search(r'_C2_t(\d)(\d)c(\d)_z(\d)(\d)r(\d)', f2)
    assert (int(m1.group(1)), int(m1.group(2)), int(m1.group(3))) == (Z[0], Z[1], a), f1
    assert tuple(int(m2.group(i)) for i in range(1, 7)) == (T[0], T[1], c, Z[0], Z[1], r), f2

    def hexok(t):
        s1, s2, s3 = t
        return len({s1, T[0], c, r, a, s3}) == 6 or len({s2, T[1], c, r, a, s3}) == 6
    assert all(hexok(t) for t in F)
    assert len({a, r, c}) == 3
    return dict(Tc=T, c=c, Z=Z, r=r, a=a, F=F)


ELL = {47639: 32, 47640: 34, 49934: 30}   # kappa = ell/6 of the functionals gc<cls> of avgBase


def parse_avg(cls, Js, fs):
    sig = None
    for a, (J, f) in enumerate(zip(Js, fs)):
        assert f.endswith('_AVG_c%d.json' % a), f
        n = J['nodes']
        assert len(n) == 2 and n[1]['req'][2] == a and len(J['mrows']) == 1
        s = tuple(n[1]['req'][:2])
        assert sig is None or sig == s
        sig = s
    return dict(sigma=sig, ell=ELL[cls])


def regions_of(cls, files):
    """Group the files (paths relative to prover/lanes) into regions."""
    Js = {f: json.load(open(os.path.join(LANES, f))) for f in files}
    S0 = None
    for f, J in Js.items():
        S = [tuple(s) for s in J['S']]
        assert S == sorted(S), f
        assert S0 is None or S == S0, f
        S0 = S
        assert not J.get('ghyps') and not J.get('gcl'), f
    m = mask(S0)
    byH = {}
    for f, J in Js.items():
        byH.setdefault(hkey(J['hyps']), []).append(f)
    regs = []
    for k, fs in byH.items():
        H = json.loads(k)
        c1 = [f for f in fs if '_C1_' in f]
        c2 = [f for f in fs if '_C2_' in f]
        av = sorted([f for f in fs if '_AVG_' in f], key=lambda f: int(f[-6]))
        pl = [f for f in fs if f not in c1 + c2 + av]
        if c1 or c2:
            assert len(c1) == 1 and len(c2) == 1 and not av and not pl, fs
            regs.append(dict(kind='pair', H=H, C1=c1[0], C2=c2[0], **parse_pair(Js[c1[0]], Js[c2[0]], c1[0], c2[0])))
        elif av:
            assert len(av) == 6 and not pl, fs
            regs.append(dict(kind='avg', H=H, files=av, **parse_avg(cls, [Js[f] for f in av], av)))
        else:
            assert len(pl) == 1 and not Js[pl[0]].get('mrows'), fs
            regs.append(dict(kind='single', H=H, file=pl[0]))
    regs.sort(key=lambda r: r.get('C1', r.get('file', r.get('files', [''])[0])))
    return m, S0, regs


# ------------------------------------------------------------------ the Python mirror of coverOk
PERMS = [list(p) for p in itertools.permutations(range(6))]
CELLS = [(a, b) for a in range(6) for b in range(6)]


def act(rho, e, s):
    return (rho[s[1]], rho[s[0]]) if e else (rho[s[0]], rho[s[1]])


def stab(m):
    return [(rho, e) for rho in PERMS for e in (False, True)
            if all(((m >> (6 * act(rho, e, s)[0] + act(rho, e, s)[1])) & 1) == ((m >> (6 * s[0] + s[1])) & 1) for s in CELLS)]


def diag_of(h):
    co, k = h
    if k == 0 and len(co) == 2 and co[0][1] == 1 and co[1][1] == -1 and co[0][0][0] == co[0][0][1] and co[1][0][0] == co[1][0][1]:
        return co[0][0][0], co[1][0][0]
    return None


def coef_img(co, f, t):
    return sum(k for c, k in co if f(tuple(c)) == t)


def img_ok(rho, e, h, c):
    return h[1] <= c[1] and all(coef_img(h[0], lambda s: act(rho, e, s), t) == coef_img(c[0], lambda s: s, t) for t in CELLS)


def holds_in(L, rho, e, ctx, h):
    d = diag_of(h)
    if d is not None and L.index(rho[d[0]]) <= L.index(rho[d[1]]):
        return True
    return any(img_ok(rho, e, h, c) for c in ctx)


def cover_ok(m, ctx, Hs, G=None):
    G = G if G is not None else stab(m)
    bad = []
    for L in PERMS:
        if not any(all(holds_in(L, rho, e, ctx, h) for h in H) for rho, e in G for H in Hs):
            bad.append(L)
    return not bad, bad


def neg_of(h1, h2):
    return h2[1] <= -h1[1] and all(coef_img(h2[0], lambda s: s, t) == -coef_img(h1[0], lambda s: s, t) for t in CELLS)


# ------------------------------------------------------------------ the classes
out = []
for cls in SAMPLE + FINITE:
    cl = closure(cls)
    kind = 'sample' if cls in SAMPLE else 'finite'
    files = [f['file'] for f in cl['files']]
    for f in cl['files']:
        assert md5(os.path.join(LANES, f['file'])) == f['md5'], f
    rec = record_md5s(cls)
    for f in files:
        b = os.path.basename(f)
        if b in rec:
            assert rec[b] == md5(os.path.join(LANES, f)), f
    if kind == 'sample':
        files = [f for f in files if '_AW_' not in f]
        assert all(os.path.basename(f) in rec for f in files), cls
    m, S, regs = regions_of(cls, files)
    assert m == (smp if kind == 'sample' else fin)[cls], cls
    G = stab(m)
    Hs = [r['H'] for r in regs]
    if kind == 'sample':
        tree = dict(ctx=[THR], cover=list(range(len(regs))))
    elif cls == 8494:
        h1 = [[[[1, 1], 2], [[1, 3], -3]], 0]
        n1 = [[[[1, 3], 3], [[1, 1], -2]], 0]
        h2 = [[[[1, 1], 3], [[1, 3], -2]], 0]
        n2 = [[[[1, 3], 2], [[1, 1], -3]], 0]
        h3 = [[[[1, 1], 4], [[1, 3], -1]], 0]
        n3 = [[[[1, 3], 1], [[1, 1], -4]], 0]
        iv = {k: i for i, r in enumerate(regs) for k in ('m2o5_3o5', 'm3o5_4o5', 'm4o5_1') if k in r['C1']}
        orb = [i for i, r in enumerate(regs) if '_free_' not in r['C1']]
        tree = dict(ctx=[], split=[h1, n1],
                    left=dict(ctx=[h1], cover=orb),
                    right=dict(ctx=[n1], split=[h2, n2],
                               left=dict(ctx=[h2, n1], cover=[iv['m2o5_3o5']]),
                               right=dict(ctx=[n2, n1], split=[h3, n3],
                                          left=dict(ctx=[h3, n2, n1], cover=[iv['m3o5_4o5']]),
                                          right=dict(ctx=[n3, n2, n1], cover=[iv['m4o5_1']]))))
    else:
        tree = dict(ctx=[], cover=list(range(len(regs))))

    def run(t):
        if 'split' in t:
            a, b = t['split']
            assert neg_of(a, b), (cls, a, b)
            assert t['left']['ctx'] == [a] + t['ctx'] and t['right']['ctx'] == [b] + t['ctx']
            return run(t['left']) and run(t['right'])
        ok, bad = cover_ok(m, t['ctx'], [Hs[i] for i in t['cover']], G)
        t['ok'] = ok
        if not ok:
            print('  cls', cls, 'ctx', t['ctx'], 'uncovered orders', len(bad), bad[:3])
        return ok
    ok = run(tree)
    print(cls, kind, 'mask', m, 'files', len(files), 'regions', len(regs), [r['kind'] for r in regs], '|Stab|', len(G), 'cover', ok)
    if '--neg' in sys.argv and 'split' not in tree:
        for i in range(len(regs)):
            ok2, _ = cover_ok(m, tree['ctx'], [Hs[j] for j in range(len(regs)) if j != i], G)
            print('    drop', i, os.path.basename(regs[i].get('C1', regs[i].get('file', regs[i].get('files', [''])[0]))), 'still covered' if ok2 else 'not covered')
    out.append(dict(cls=cls, kind=kind, mask=m, S=S, regions=regs, tree=tree, stab=len(G), ok=ok,
                    files={f: md5(os.path.join(LANES, f)) for f in files}))
json.dump(out, open(OUT, 'w'), indent=1)
print('written', OUT, len(out), 'classes; all covered:', all(o['ok'] for o in out))
