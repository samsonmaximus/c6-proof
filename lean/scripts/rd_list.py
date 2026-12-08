#!/usr/bin/env python3
"""rd_list.py — the row-dichotomy pairs (paper Proposition 5.6) of record for the Lean targets
(lane L-LEAN-RD).  Nothing here is trusted: the Lean checker re-reads the files.

Targets:
  * `sample`: the 272 classes of `data/census/singles_sample.txt` whose low region `t ≤ θλ` is one
    row-dichotomy pair: 263 entries of kind `AW+pair` of `LQT/sf_closed_new.json` (in the sample
    list) and 9 entries of `LQT/sf_closed.json` with `lo.kind = "one plain pair on t<=2.04lam"`.
  * `finite`: the 65 classes of `data/census/singles_finite.txt` with a pair in
    `LQT/ns_closures.json` (paper §7: "65 are excluded by one row-dichotomy pair").

For every pair: the md5 of both files is compared with the record; the file is parsed and its
data (support, hypotheses split into order pairs P and thresholds T, cells/colours T,c,Z,r,a,
the set F' of the zero row of (C1)) is written to `prover/lanes/LLEANRD/pairs.json`.
"""
import json, os, hashlib, sys
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
W = os.path.join(L, '..')
LQT = os.path.join(W, 'prover', 'lanes', 'LQT')
OUT = os.path.join(W, 'prover', 'lanes', 'LLEANRD', 'pairs.json')

smp = {int(l.split()[0]): int(l.split()[1]) for l in open(os.path.join(L, 'data', 'census', 'singles_sample.txt')) if l.strip()}
fin = {int(l.split()[0]): int(l.split()[1]) for l in open(os.path.join(L, 'data', 'census', 'singles_finite.txt')) if l.strip()}
mask = lambda S: sum(1 << (6 * a + b) for a, b in S)


def md5(p):
    return hashlib.md5(open(p, 'rb').read()).hexdigest()


def find(name):
    for d in ('certs', 'certs_sf'):
        p = os.path.join(LQT, d, name)
        if os.path.exists(p):
            return os.path.relpath(p, W)
    raise FileNotFoundError(name)


recs = []   # (group, cls, mask, C1, C1md5, C2, C2md5, extra)
a = json.load(open(os.path.join(LQT, 'sf_closed.json')))
b = json.load(open(os.path.join(LQT, 'sf_closed_new.json')))
for x in b:
    if x['kind'] == 'AW+pair' and x['cls'] in smp:
        i1 = [i for i, f in enumerate(x['files']) if '_C1_' in f]
        i2 = [i for i, f in enumerate(x['files']) if '_C2_' in f]
        assert len(i1) == 1 and len(i2) == 1
        recs.append(('sample', x['cls'], smp[x['cls']], x['files'][i1[0]], x['md5'][i1[0]],
                     x['files'][i2[0]], x['md5'][i2[0]], {'theta': x['theta']}))
for v in a.values():
    lo = v['lo']
    if lo.get('kind') == 'one plain pair on t<=2.04lam':
        assert v['cls'] in smp
        recs.append(('sample', v['cls'], smp[v['cls']], lo['C1'], lo['C1_md5'], lo['C2'], lo['C2_md5'],
                     {'theta': '2.04'}))
ns = json.load(open(os.path.join(LQT, 'ns_closures.json')))
for x in ns:
    if x['cls'] in fin:
        recs.append(('finite', x['cls'], fin[x['cls']], x['C1'], x['C1_md5'], x['C2'], x['C2_md5'],
                     {'rec_' + k: x[k] for k in ('order', 'form', 'Z', 'r', 'a', 'T', 'c', 'U_pair', 'V_pair', 'tree')}))
assert len([r for r in recs if r[0] == 'sample']) == 272, len([r for r in recs if r[0] == 'sample'])
assert len([r for r in recs if r[0] == 'finite']) == 65
assert len({(r[0], r[1]) for r in recs}) == len(recs)


def parse_name(n):
    """`..._C1_z22a3_u01v01_...`, `..._C2_t44c5_z22r2...`"""
    import re
    m1 = re.search(r'_C1_z(\d)(\d)a(\d)_', n)
    m2 = re.search(r'_C2_t(\d)(\d)c(\d)_z(\d)(\d)r(\d)', n)
    return m1, m2


out = []
bad = []
for g, cls, m, f1, h1, f2, h2, ex in recs:
    p1, p2 = find(f1), find(f2)
    if md5(os.path.join(W, p1)) != h1 or md5(os.path.join(W, p2)) != h2:
        bad.append((cls, 'md5'))
        continue
    J1 = json.load(open(os.path.join(W, p1)))
    J2 = json.load(open(os.path.join(W, p2)))
    S1 = [tuple(s) for s in J1['S']]
    S2 = [tuple(s) for s in J2['S']]
    assert S1 == S2, cls
    assert J1['hyps'] == J2['hyps'], cls
    # the C2 instance: two nodes, one coverage word under the root on T with colour c, one zero row
    n2 = J2['nodes']
    assert len(n2) == 2 and n2[1]['words'] == [0, 1, 2] and n2[1]['parents'] == [0] and n2[1]['new'] == [2] and n2[1]['trig'] is None, cls
    T = tuple(n2[1]['req'][:2]); c = n2[1]['req'][2]
    assert len(J2['mrows']) == 1 and J2['mrows'][0]['node'] == 1 and J2['mrows'][0]['dco'] == [], cls
    (tco,) = [J2['mrows'][0]['tco']]
    assert len(tco) == 1 and tco[0][1] == -1, cls
    Z = tuple(tco[0][0][:2]); r = tco[0][0][2]
    # the C1 instance: node 1 = cov(root, Z, a)
    n1 = J1['nodes']
    assert n1[1]['words'] == [0, 1, 2] and n1[1]['parents'] == [0] and n1[1]['new'] == [2] and n1[1]['trig'] is None, cls
    assert tuple(n1[1]['req'][:2]) == Z, cls
    aa = n1[1]['req'][2]
    assert len(J1['mrows']) == 1 and J1['mrows'][0]['node'] == 1 and J1['mrows'][0]['dco'] == [], cls
    F = [t for t, co in J1['mrows'][0]['tco']]
    assert all(co == -1 for t, co in J1['mrows'][0]['tco']), cls
    m1, m2 = parse_name(f1), parse_name(f2)
    assert m1[0] and m2[1]
    assert (int(m1[0].group(1)), int(m1[0].group(2)), int(m1[0].group(3))) == (Z[0], Z[1], aa), (cls, f1)
    assert tuple(int(m2[1].group(i)) for i in range(1, 7)) == (T[0], T[1], c, Z[0], Z[1], r), (cls, f2)
    # hypotheses: order pairs then thresholds
    P, TT, other, HS = [], [], [], []
    for co, k in J1['hyps']:
        if len(co) == 6 and [cc for cc, _ in co] == [[i, i] for i in range(6)] and len({v for _, v in co}) == 1:
            TT.append((co[0][1], k)); HS.append(('T', co[0][1], k))
        elif len(co) == 2 and k == 0 and co[0][1] == 1 and co[1][1] == -1 and co[0][0][0] == co[0][0][1] and co[1][0][0] == co[1][0][1]:
            P.append((co[0][0][0], co[1][0][0])); HS.append(('P', co[0][0][0], co[1][0][0]))
        else:
            other.append((co, k)); HS.append(('X', co, k))
    # the hexagon test for F'
    def hexok(t):
        s1, s2, s3 = t
        u = len({s1, T[0], c, r, aa, s3}) == 6
        v = len({s2, T[1], c, r, aa, s3}) == 6
        return u or v
    hex_all = all(hexok(t) for t in F)
    canon = S1 == sorted(S1) and mask(S1) == m
    out.append(dict(group=g, cls=cls, mask=m, C1=p1, C1_md5=h1, C2=p2, C2_md5=h2, S=S1, canon=canon,
                    maskS=mask(S1), P=P, T=TT, HS=HS, other=other, Tc=T, c=c, Z=Z, r=r, a=aa, F=F,
                    hex=hex_all, n1=len(n1), n1defs=len([n for n in n1 if n['new']]),
                    cuts1=len(J1['cuts']), cuts2=len(J2['cuts']), auts1=len(J1.get('auts', [])),
                    ghyps=bool(J1['ghyps'] or J1['gcl'] or J2['ghyps'] or J2['gcl']),
                    minagr=(J1['minagr'], J2['minagr']), size1=os.path.getsize(os.path.join(W, p1)), **ex))
json.dump(out, open(OUT, 'w'), indent=0)
print(len(out), 'pairs written;', 'bad:', bad)
