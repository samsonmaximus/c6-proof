#!/usr/bin/env python3
"""tqbundle.py (L-QT): verifier of a TRIANGLE CERTIFICATE (TPROOF.md section 3).  Uses tqverify.py (the independent verifier) for
the instances; shares no code with the engine dq.py or with tri.py.

  python3 tqbundle.py bundle.json [outdir] [--timeout=SEC]

bundle.json:  S, hyps (region of D-space, format of the instance certificates), classes [T1,T2,T3] (lists of cells),
              colours [g1,c1,g2,c2,g3,c3], weights [a1,a2,a3], q,  instances [{i, cell, cert}]  (cert = file name next to the bundle).
Checks
  1. the colours are the six colours; a_i >= 1 integers (POSITIVE weights), q > 0,  a1 + a2 + a3 <= q   (weights with sum > 1 are
     REJECTED: the rule is false for them; a zero weight is REJECTED: the rule then says nothing, REF_30);  every class is a non-empty
     set of cells of S;
  2. there is exactly one instance for every i in {1,2,3} and every cell of T_i;
  3. each instance certificate has the same S, minagr = on, exactly the hypotheses of the bundle (same list), no guarded facts;
     its node 1 is the UNCONDITIONAL coverage node cov(root, cell, c_i) (the designated word w);
     its list of mixed rows is exactly the one row of link i:  node 1,  coefficient q on every type (s, x), s in T_j, x != g_j,
     and coefficient a_i on every cell of T_j   (j = target of i:  1 -> 3, 3 -> 2, 2 -> 1);
  4. each instance certificate passes tqverify.verify:  every cut and every image re-derived from integers, CaDiCaL
     `s UNSATISFIABLE`, drat-trim `s VERIFIED`, header = clause count of the file.
Prints one JSON record (appended to results_qt.jsonl).
"""
import sys, os, json, hashlib
import tqverify
TGT = {1: 3, 3: 2, 2: 1}


def norm_hyps(H): return [(sorted((tuple(k), int(v)) for k, v in co), int(ka)) for co, ka in H]


def check(path, out=None, tmo=1100):
    B = json.load(open(path)); d = os.path.dirname(os.path.abspath(path)); out = out or d
    S = sorted(tuple(s) for s in B['S']); Sset = set(S); assert len(Sset) == len(S)
    col = [int(x) for x in B['colours']]; assert sorted(col) == list(range(6)), 'colours must be the six colours'
    g = {1: col[0], 2: col[2], 3: col[4]}; c = {1: col[1], 2: col[3], 3: col[5]}
    a = {i + 1: B['weights'][i] for i in range(3)}; q = B['q']
    assert isinstance(q, int) and q > 0 and all(isinstance(x, int) for x in a.values())
    assert all(x >= 1 for x in a.values()), 'every weight must be positive (REF_30: with a zero weight the rule says nothing)'
    assert a[1] + a[2] + a[3] <= q, 'weights with sum > 1: the triangle rule does not hold for them'
    T = {i + 1: sorted(tuple(s) for s in B['classes'][i]) for i in range(3)}
    for i in (1, 2, 3): assert T[i] and len(set(T[i])) == len(T[i]) and all(s in Sset for s in T[i]), 'class %d' % i
    need = {(i, s) for i in (1, 2, 3) for s in T[i]}; got = {}
    for e in B['instances']:
        key = (int(e['i']), tuple(e['cell'])); assert key in need and key not in got; got[key] = e
    assert set(got) == need, 'an instance is missing'
    hy = norm_hyps(B['hyps']); recs = []; ok = True
    for (i, s), e in sorted(got.items()):
        f = os.path.join(d, e['cert']); J = json.load(open(f)); j = TGT[i]
        assert sorted(tuple(x) for x in J['S']) == S and J['minagr'] is True and norm_hyps(J.get('hyps', [])) == hy and not J.get('ghyps') and not J.get('gcl')
        n1 = J['nodes'][1]; assert n1['id'] == 1 and n1['words'] == [0, 1, 2] and n1['parents'] == [0] and n1['trig'] is None and n1['new'] == [2] and n1['req'] == [s[0], s[1], c[i]]
        exp_t = {(t[0], t[1], x): q for t in T[j] for x in range(6) if x != g[j]}; exp_d = {t: a[i] for t in T[j]}
        mr = J.get('mrows', [])
        assert len(mr) == 1 and mr[0]['node'] == 1, 'exactly one mixed row, on node 1'
        assert {tuple(t): int(x) for t, x in mr[0]['tco']} == exp_t and len(mr[0]['tco']) == len(exp_t), 'mixed row (types) differs from the row of the bundle'
        assert {tuple(t): int(x) for t, x in mr[0]['dco']} == exp_d and len(mr[0]['dco']) == len(exp_d), 'mixed row (cells) differs from the row of the bundle'
        r = tqverify.verify(f, out, tmo, log=True); r['i'] = i; r['cell'] = list(s); recs.append(r)
        ok &= r['result'] == 's UNSATISFIABLE' and r['check'] == 's VERIFIED' and r['header_ok']
    rec = dict(bundle=os.path.basename(path), bundle_md5=hashlib.md5(open(path, 'rb').read()).hexdigest(), name=B.get('name', ''), kind='triangle', colours=col, weights=[a[1], a[2], a[3]], q=q,
               classes=[[list(s) for s in T[i]] for i in (1, 2, 3)], hyps=len(hy), instances=[dict(i=r['i'], cell=r['cell'], cert=r['cert'], cert_md5=r['cert_md5'], cnf_md5=r['md5'], header=r['header'], file_clauses=r['file_clauses'],
               header_ok=r['header_ok'], cuts=r['cuts'], cuts_using_mrows=r['cuts_using_mrows'], result=r['result'], check=r['check']) for r in recs], verdict='TRIANGLE CERTIFIED' if ok else 'NOT CERTIFIED')
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_qt.jsonl'), 'a') as f: f.write(json.dumps(rec) + '\n')
    return rec


def check_linear(path, out=None, tmo=1100):
    """Triangle certificate with thresholds LINEAR in D (TPROOF.md section 7).  Bundle: kind 'triangle_linear', S, hyps, classes, colours, q,
    links = three entries {i, type 'C', a}  (constant weight a/q, a >= 1)  or  {i, type 'L', form [[cell, coef]..], m, M, pos_cell}:
        mixed row of link i:   q * mu_w(rows of T_j with w != g_j)  -  sum_s form(s) D(s)  >=  0 ,       j = target of i.
    Exact checks at EVERY VERTEX of the region K = {D >= 0 on S, line sums 1, hypotheses} (polyv.py, rational arithmetic):
        (P) form_i(D) >= D(pos_cell_i)                      (so the threshold is positive for every real D, where D >= 1 on S);
        (B) M_i * D(T_j) >= m_i                             (lower bound m_i/M_i * lam for the size of the target class);
        (S) sum over type-L links of (M_i/m_i) * form_i(D)  <=  q - (sum of the a of the type-C links)      [times lam].
    Then alpha_i(D) := form_i(D)/(q D(T_j)) (type L), a/q (type C) are positive with sum <= 1 for every D of the region."""
    import polyv
    from fractions import Fraction as Fr
    B = json.load(open(path)); d = os.path.dirname(os.path.abspath(path)); out = out or d; assert B['kind'] == 'triangle_linear'
    S = sorted(tuple(s) for s in B['S']); Sset = set(S); assert len(Sset) == len(S)
    col = [int(x) for x in B['colours']]; assert sorted(col) == list(range(6)), 'colours must be the six colours'
    g = {1: col[0], 2: col[2], 3: col[4]}; c = {1: col[1], 2: col[3], 3: col[5]}; q = B['q']; assert isinstance(q, int) and q > 0
    T = {i + 1: sorted(tuple(s) for s in B['classes'][i]) for i in range(3)}
    for i in (1, 2, 3): assert T[i] and len(set(T[i])) == len(T[i]) and all(s in Sset for s in T[i]), 'class %d' % i
    L = {int(e['i']): e for e in B['links']}; assert sorted(L) == [1, 2, 3] and len(B['links']) == 3
    hyd = [({tuple(k): int(v) for k, v in co}, int(ka)) for co, ka in B['hyps']]
    V, dim = polyv.vertices(S, hyd); assert V, 'the region has no vertex (empty region)'
    AC = 0; lin = []; form = {}
    for i in (1, 2, 3):
        e = L[i]; j = TGT[i]
        if e['type'] == 'C':
            assert isinstance(e['a'], int) and e['a'] >= 1; AC += e['a']; form[i] = {t: e['a'] for t in T[j]}
        else:
            assert e['type'] == 'L' and isinstance(e['m'], int) and isinstance(e['M'], int) and e['m'] >= 1 and e['M'] >= 1
            f = {}
            for cell, x in e['form']:
                cell = tuple(cell); assert cell in Sset and cell not in f and isinstance(x, int); f[cell] = x
            pc = tuple(e['pos_cell']); assert pc in Sset; form[i] = f; lin.append(i)
            for v in V:
                assert sum(Fr(x) * v[s] for s, x in f.items()) - v[pc] >= 0, '(P) fails at a vertex, link %d' % i
                assert e['M'] * sum(v[t] for t in T[j]) - e['m'] >= 0, '(B) fails at a vertex, link %d' % i
    for v in V:
        assert sum(Fr(L[i]['M'], L[i]['m']) * sum(Fr(x) * v[s] for s, x in form[i].items()) for i in lin) <= q - AC, '(S) fails at a vertex'
    assert AC <= q
    need = {(i, s) for i in (1, 2, 3) for s in T[i]}; got = {}
    for e in B['instances']:
        key = (int(e['i']), tuple(e['cell'])); assert key in need and key not in got; got[key] = e
    assert set(got) == need, 'an instance is missing'
    hy = norm_hyps(B['hyps']); recs = []; ok = True
    for (i, s), e in sorted(got.items()):
        f = os.path.join(d, e['cert']); J = json.load(open(f)); j = TGT[i]
        assert sorted(tuple(x) for x in J['S']) == S and J['minagr'] is True and norm_hyps(J.get('hyps', [])) == hy and not J.get('ghyps') and not J.get('gcl')
        n1 = J['nodes'][1]; assert n1['id'] == 1 and n1['words'] == [0, 1, 2] and n1['parents'] == [0] and n1['trig'] is None and n1['new'] == [2] and n1['req'] == [s[0], s[1], c[i]]
        exp_t = {(t[0], t[1], x): q for t in T[j] for x in range(6) if x != g[j]}; mr = J.get('mrows', [])
        assert len(mr) == 1 and mr[0]['node'] == 1, 'exactly one mixed row, on node 1'
        assert {tuple(t): int(x) for t, x in mr[0]['tco']} == exp_t and len(mr[0]['tco']) == len(exp_t), 'mixed row (types) differs from the row of the bundle'
        assert {tuple(t): int(x) for t, x in mr[0]['dco'] if int(x) != 0} == {t: x for t, x in form[i].items() if x != 0} and len(mr[0]['dco']) == len({tuple(t) for t, x in mr[0]['dco']}), 'mixed row (cells) differs from the row of the bundle'
        r = tqverify.verify(f, out, tmo, log=True); r['i'] = i; r['cell'] = list(s); recs.append(r)
        ok &= r['result'] == 's UNSATISFIABLE' and r['check'] == 's VERIFIED' and r['header_ok']
    rec = dict(bundle=os.path.basename(path), bundle_md5=hashlib.md5(open(path, 'rb').read()).hexdigest(), name=B.get('name', ''), kind='triangle_linear', colours=col, q=q, links=B['links'], region_vertices=len(V), region_dimension=dim,
               classes=[[list(s) for s in T[i]] for i in (1, 2, 3)], hyps=len(hy), instances=[dict(i=r['i'], cell=r['cell'], cert=r['cert'], cert_md5=r['cert_md5'], cnf_md5=r['md5'], header=r['header'], file_clauses=r['file_clauses'],
               header_ok=r['header_ok'], cuts=r['cuts'], cuts_using_mrows=r['cuts_using_mrows'], result=r['result'], check=r['check']) for r in recs], verdict='TRIANGLE CERTIFIED' if ok else 'NOT CERTIFIED')
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_qt.jsonl'), 'a') as fh: fh.write(json.dumps(rec) + '\n')
    return rec


if __name__ == '__main__':
    args = [x for x in sys.argv[1:] if not x.startswith('--')]; tmo = 1100
    for o in sys.argv[1:]:
        if o.startswith('--timeout='): tmo = int(o.split('=')[1])
    fn = check_linear if json.load(open(args[0])).get('kind') == 'triangle_linear' else check
    rec = fn(args[0], args[1] if len(args) > 1 else None, tmo); print(json.dumps(rec), flush=True)
