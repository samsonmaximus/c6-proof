#!/usr/bin/env python3
"""ns_stmt.py: check that a pair of certificates (C1, C2) has EXACTLY the form required by Proposition 12.2 (TPROOF section 12), reading only the two JSON files.
 Shares no code with nscheme2.py.  Checks:
  * same support S, rule of record on (minagr), no ghyps/gcl, same hypotheses in both files;
  * hypotheses: every one is D(i,i) - D(j,j) >= 0 and the set equals  REGION(d,c2) + ORDER  or  ORDER alone, where
      REGION(d,c2) = {D(x,x) >= D(g,g): x in {d,c2}, g active, g not in {d,c2}}   (cover by the two largest active diagonal cells; the pair is found by search),
      ORDER = {D(i,i) >= D(j,j): i < j, the transposition (i j) of colours maps S onto itself (and {d,c2} onto itself, and every EXTRA hypothesis onto an EXTRA hypothesis)}   (WLOG by renaming);
      EXTRA = hypotheses k1*D(s) >= k2*D(s') on two cells that are not of the form above: accepted and REPORTED (field extra); the cover of D-space by them is argued in the text;
  * C2: two nodes; node 1 = a word with colour c on a row of the T-cell, c not in T; one mixed row  -mu_1(x,y,r) >= 0  with (x,y) = Z in S;
  * C1: node 1 = a word with colour a on a row of the Z-cell, a not in Z; a, r, c pairwise distinct; one mixed row with all coefficients -1, no D-part, on a SUBSET of
        the types of N (U-side: {s1,m} = complement of {a,r,c,x'}; V-side: {s2,m} = complement of {a,r,c,y'}), at least one side defined;
        every further node is a conditional word below node 1: trigger type (g,g,m) with (g1,g2) in S, required colour not in {g1,g2}.
 python3 ns_stmt.py C1.json C2.json   -> one JSON line (appended to ns_stmt.jsonl) with the parameters and ok."""
import sys, os, json, itertools
def load(f):
    J = json.load(open(f)); S = {tuple(s) for s in J['S']}
    assert J['minagr'] is True and not J.get('ghyps') and not J.get('gcl'), 'rule of record / extra hypotheses'
    H = set(); E = set(); T_ = set()
    for co, kap in J['hyps']:
        d = {tuple(c): v for c, v in co}
        if kap in (102, -102, 51, -51) and d == {(g, g): (50 if kap > 0 else -50) for g in range(6) if (g, g) in S}:      # 50 t >= / <= |kap| lam, t = agr(u,v): invariant under every colour permutation
            T_.add(('t>=' if kap > 0 else 't<=') + ('2.04lam' if abs(kap) == 102 else '1.02lam')); continue
        assert kap == 0 and len(d) == 2 and min(d.values()) < 0 < max(d.values()) and all(c in S for c in d), 'hyp form'
        (p,) = [c for c, v in d.items() if v > 0]; (m,) = [c for c, v in d.items() if v < 0]
        if p[0] == p[1] and m[0] == m[1] and d[p] == 1 and d[m] == -1: H.add((p[0], m[0]))          # D(p,p) >= D(m,m): order or region hypothesis
        else: E.add((d[p], p, -d[m], m))                                                              # k1*D(p) >= k2*D(m): an EXTRA region hypothesis, reported, its cover is argued in the text
    return J, S, H, E, sorted(T_)
def explain(S, H, E=frozenset()):
    act = [g for g in range(6) if (g, g) in S and any(a != b and g in (a, b) for a, b in S)]
    def transp(keep):
        out = set()
        for i, j in itertools.combinations(range(6), 2):
            pi = list(range(6)); pi[i], pi[j] = j, i
            if {(pi[a], pi[b]) for a, b in S} == S and (keep is None or {pi[keep[0]], pi[keep[1]]} == set(keep)) and {(k1, (pi[p[0]], pi[p[1]]), k2, (pi[m[0]], pi[m[1]])) for k1, p, k2, m in E} == set(E): out.add((i, j))
        return out
    if H == set(): return 'free'
    if H == transp(None): return 'order'
    if E and H < transp(None) and not H: return 'free'
    for d, c2 in itertools.combinations(act, 2):
        R = {(x, g) for x in (d, c2) for g in act if g not in (d, c2)}
        if H == R: return 'region(%d,%d)' % (d, c2)
        if H == R | transp((d, c2)): return 'region(%d,%d)+order' % (d, c2)
    raise AssertionError('hypotheses not recognised: %s' % sorted(H))
def check(f1, f2):
    J1, S1, H1, E1, T1 = load(f1); J2, S2, H2, E2, T2 = load(f2); assert S1 == S2 and H1 == H2 and E1 == E2 and T1 == T2, 'S or hyps differ'; S = S1; kind = explain(S, H1, E1)
    n2 = J2['nodes']; assert len(n2) == 2 and n2[0]['req'] is None and n2[1]['parents'] == [0] and n2[1]['trig'] is None
    T = tuple(n2[1]['req'][:2]); c = n2[1]['req'][2]; assert T in S and c not in T
    (m2,) = J2['mrows']; assert m2['node'] == 1 and m2['dco'] == [] and len(m2['tco']) == 1 and m2['tco'][0][1] == -1
    x, y, r = m2['tco'][0][0]; Z = (x, y); assert Z in S
    n1 = J1['nodes']; assert n1[0]['req'] is None and n1[1]['parents'] == [0] and n1[1]['trig'] is None and tuple(n1[1]['req'][:2]) == Z
    a = n1[1]['req'][2]; assert a not in Z and len({a, r, c}) == 3
    N = set(); sides = []
    for side in (0, 1):
        used = {a, r, c, T[side]}
        if len(used) == 4:
            pr = set(range(6)) - used; sides.append(('UV'[side], sorted(pr))); N |= {(s[0], s[1], m) for s in S for m in range(6) if {s[side], m} == pr}
    assert sides, 'no side defined'
    (m1,) = J1['mrows']; assert m1['node'] == 1 and m1['dco'] == [] and all(co == -1 for t, co in m1['tco']); types = {tuple(t) for t, co in m1['tco']}
    assert types <= N, 'zero row outside N'
    for nd in n1[2:]:
        assert nd['parents'] == [1] and nd['trig'][0] == 1 and list(nd['trig'][1]) == list(nd['req'][:3]), 'not a conditional word below node 1'
        g1, g2, m, c3 = nd['req']; assert (g1, g2) in S and c3 not in (g1, g2), 'conditional demand not given by covering'
    return dict(C1=os.path.basename(f1), C2=os.path.basename(f2), hyps=kind, t_hyp=T1, extra=['%d*D%s >= %d*D%s' % e for e in sorted(E1)], order=sorted(H1), Z=list(Z), a=a, r=r, T=list(T), c=c, sides=sides, zero_row_types=len(types), N_types=len(N), full_N=(types == N),
                cond_nodes=len(n1) - 2, ok=True)
if __name__ == '__main__':
    try: out = check(sys.argv[1], sys.argv[2])
    except AssertionError as e: out = dict(C1=os.path.basename(sys.argv[1]), C2=os.path.basename(sys.argv[2]), ok=False, error=str(e))
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ns_stmt.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out))
