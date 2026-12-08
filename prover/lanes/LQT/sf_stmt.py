#!/usr/bin/env python3
"""sf_stmt.py: form check of the SAMPLE-FAMILY certificates with one averaging row (TPROOF section 13), reading only the JSON file.  Shares no code with sfam.py / bary.py.
 Required: rule of record on; two nodes; node 1 = a word with the type ((0,0), c) present; exactly one mixed row, on node 1, of the form
        -6*sum_tau g(tau) mu_1(tau) + sum_s (sum_m g(s,m)) D(s) + sum_s alpha(s0) D(s) >= 0,   E := sum_i alpha_i > 0   (the last sum equals E*lam because every line of D sums to lam),
 i.e.  G(w) <= (mean of G over a uniform colour) + E*lam/6:  the D-part must be EXACTLY the mean of the type part plus a positive multiple of line 0.   kind AW: g = [m = s0] + [m = s1] (times 50/6).
 Hypotheses: reported (order pairs D(i,i) >= D(j,j), t-hypothesis, others).   python3 sf_stmt.py file ...  -> one JSON line per file, appended to sf_stmt.jsonl"""
import sys, json, os
from fractions import Fraction as Fr
for f in sys.argv[1:]:
    try:
        J = json.load(open(f)); S = {tuple(s) for s in J['S']}; assert J['minagr'] is True and not J.get('ghyps') and not J.get('gcl') and 'family_hyps' in J
        n = J['nodes']; assert len(n) == 2 and n[1]['parents'] == [0] and n[1]['trig'] is None and tuple(n[1]['req'][:2]) == (0, 0); c = n[1]['req'][2]
        (m,) = J['mrows']; assert m['node'] == 1; g = {tuple(t): Fr(-co, 6) for t, co in m['tco']}; dco = {tuple(s): -co for s, co in m['dco']}; assert all(t[:2] in S for t in g) and all(s in S for s in dco)
        al = {}                                               # dco(s) - sum_m g(s,m) must depend only on the row colour s0:  sum_s alpha(s0) D(s) = (sum_i alpha_i) * lam  (every line of D sums to lam)
        for s in S:
            ex = dco.get(s, 0) - sum(g.get((s[0], s[1], x), 0) for x in range(6)); assert al.setdefault(s[0], ex) == ex, 'D-part is not the mean of the type part plus a multiple of lam'
        assert len(al) == 6; E = sum(al.values()); assert E > 0, 'no positive epsilon'
        aw = all(g.get((s[0], s[1], x), 0) * 6 == 50 * ((x == s[0]) + (x == s[1])) for s in S for x in range(6))
        hy = []
        for co, kap in J['hyps']:
            d = {tuple(k): v for k, v in co}
            if kap in (102, -102, 51, -51) and d == {(q, q): (50 if kap > 0 else -50) for q in range(6) if (q, q) in S}: hy.append(('t>=' if kap > 0 else 't<=') + ('2.04lam' if abs(kap) == 102 else '1.02lam'))
            elif kap == 0 and len(d) == 2 and sorted(d.values()) == [-1, 1] and all(k[0] == k[1] for k in d): hy.append('D%d%d>=D%d%d' % ([k for k in d if d[k] == 1][0] + [k for k in d if d[k] == -1][0]))
            else: hy.append('other:' + json.dumps([co, kap]))
        out = dict(cert=os.path.basename(f), ok=True, case_colour=c, kind=('AW' if aw else 'AVG'), family_hyps=J['family_hyps'], eps_over_lam=str(Fr(E, 6) / max(1, max(abs(x) for x in g.values()))) + ' of max|g|', gmax=str(max(abs(x) for x in g.values())), E=str(E), hyps=hy)
    except AssertionError as e: out = dict(cert=os.path.basename(f), ok=False, error=str(e))
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sf_stmt.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out))
