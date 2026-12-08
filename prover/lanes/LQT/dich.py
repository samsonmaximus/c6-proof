#!/usr/bin/env python3
"""dich.py (L-QT, round 4, task 2): the one-word instances of the dichotomy (TPROOF section 11) in the measure-coupled engine (all N at once).
 Support: 4-leaf star with centre (D(0,0) > 0, i.e. every centre size), leaves sorted n1 <= n2 <= n3 <= n4 (renaming), optional extra hypotheses.
 Instances (node 1 = (u, v, w), unconditional; rows are mixed rows of TPROOF section 2):
   alpha g c K Q : w covers a row of A_g in leaf colour c;  Q * mu{(5,5,x): x != 5} >= K * D(5,5)      (w leaves colour 5 on >= K/Q of A_5)
   beta  a g K Q : w covers a row of A_5 in leaf colour a;  Q * mu{(g,g,x): x != g} >= K * D(g,g)      (w leaves colour g on >= K/Q of A_g)
   g1 a l [l' ..]: w covers a row of A_5 in colour a and w in N_l for every listed l  (no cell {0,l} against u or v: such types have measure 0)
   g2 g c l [l'] : w covers a row of A_g in colour c and w in N_l for every listed l
   bm a g1[g2[g3]]: w covers a row of A_5 in colour a and w != g on ALL of A_g for the listed g  (type (g,g,g) has measure 0)
   am g c        : w covers a row of A_g in colour c and w != 5 on ALL of A_5
   j a1 a2 [..]  : words w_1, w_2, .. with colours a1, a2, .. at ONE common row of A_5 (chain of unconditional nodes), w_i in N_{a_j} for all j != i
 Option 'hand': the 12 conditional words of TPROOF section 8 below node 1.   'tree=T1+T2..': T in hand | c | ac | pin (L-QR's small trees) | leaf<l>
 (conditional words on the rows of the cells (0,l), (l,0): IF w has the third colour e there, a word covers one such row in a colour outside {0,l,e}).   Option 'norule': without the rule of record.   'x=NAME': export a certificate if INFEASIBLE.
   python3 dich.py TL KIND args... [hand] [norule] [x=NAME] [lo=..] [hi=..]"""
import sys, os, json, time
import dq, diag_cover, s4c_cover
HERE = os.path.dirname(os.path.abspath(__file__)); S = sorted(dq.parse_S('11111./11..../1.1.../1..1../1...1./.....1'))
def NL_types(l): return [(s[0], s[1], x) for s in S for x in range(6) if {s[0], x} == {0, l} or {s[1], x} == {0, l}]
def xhyp(spec):
    """'k1*l1>=k2*l2' -> k1*n_{l1} >= k2*n_{l2} (on the cells (0,l) and (l,0))."""
    l, r = spec.split('>='); k1, l1 = map(int, l.split('*')); k2, l2 = map(int, r.split('*'))
    return [({(0, l1): k1, (0, l2): -k2}, 0), ({(l1, 0): k1, (l2, 0): -k2}, 0)]
def build(kind, args, hand=False, minagr=True, lo=0, hi=100, order=True, extra=()):
    hy = s4c_cover.region(lo, hi, order)
    for e in extra: hy += xhyp(e)
    I = dq.Inst(S, minagr=minagr, hyps=hy)
    if kind == 'alpha':
        g, c, K, Q = args; n = I.add_cov(0, (g, g), c); I.add_mrow(n, {(5, 5, x): Q for x in range(6) if x != 5}, {(5, 5): K}); d, c2 = g, c
    elif kind == 'beta':
        a, g, K, Q = args; n = I.add_cov(0, (5, 5), a); I.add_mrow(n, {(g, g, x): Q for x in range(6) if x != g}, {(g, g): K}); d, c2 = 5, a
    elif kind == 'g1':      # args a, l1 [, l2 [, l3]]: w in N_l for every listed l (one mixed row per l)
        a = args[0]; n = I.add_cov(0, (5, 5), a); d, c2 = 5, a
        for l in args[1:]: I.add_mrow(n, {t: -1 for t in NL_types(l)}, {})
    elif kind == 'g2':      # args g, c, l1 [, l2]
        g, c = args[0], args[1]; n = I.add_cov(0, (g, g), c); d, c2 = g, c
        for l in args[2:]: I.add_mrow(n, {t: -1 for t in NL_types(l)}, {})
    elif kind == 'bm':
        a = args[0]; n = I.add_cov(0, (5, 5), a); I.add_mrow(n, {(g, g, g): -1 for g in args[1:]}, {}); d, c2 = 5, a
    elif kind == 'am':
        g, c = args; n = I.add_cov(0, (g, g), c); I.add_mrow(n, {(5, 5, 5): -1}, {}); d, c2 = g, c
    elif kind == 'j':       # args a1, a2 [, a3 [, a4]]: words w_i with colour a_i at ONE common row of A_5 (a chain of unconditional coverage nodes),
        # and w_i in N_{a_j} for every j != i.   The mixed rows sit on the node where the word is introduced... on the LAST node (all words present).
        cols = list(args); n = I.add_cov(0, (5, 5), cols[0]); chain = [n]; sig = (5, 5, cols[0])
        for a_ in cols[1:]:
            n = I.add_cov(n, sig, a_); chain.append(n); sig = sig + (a_,)
        m = len(cols); tco = {}
        for s in S:
            for xs in __import__('itertools').product(range(6), repeat=m):
                if any({s[0], xs[i]} == {0, cols[j]} or {s[1], xs[i]} == {0, cols[j]} for i in range(m) for j in range(m) if i != j): tco[(s[0], s[1]) + xs] = -1
        I.add_mrow(n, tco, {}); d, c2 = 5, cols[0]; hand = False
    else: raise ValueError(kind)
    if hand is True: hand = 'hand'
    for tr in (hand.split('+') if hand else []):
        if tr == 'hand': lst = diag_cover.hand(d, c2)
        elif tr == 'c': lst = [((c2, c2, c2), c3) for c3 in range(6) if c3 != c2]                         # L-QR's T^c
        elif tr == 'ac': lst = [((g_, g_, g_), c3) for g_ in (d, c2) for c3 in range(6) if c3 != g_]       # T^{ac}
        elif tr == 'pin': lst = [((5, 5, 5), c3) for c3 in range(5)]                                       # T^pin
        elif tr.startswith('leaf'):                                                                        # conditional words ON the leaf rows of leaf l
            l_ = int(tr[4:]); lst = [((s0, s1, e), c3) for (s0, s1) in ((0, l_), (l_, 0)) for e in range(6) if e not in (0, l_) for c3 in range(6) if c3 not in (0, l_, e)]
        else: raise ValueError(tr)
        for sig, c3 in lst:
            if sig == (d, d, c2): continue
            I.add_cov(n, sig, c3)
    I.finalize(); return I, n
def run(kind, args, tl, hand=False, minagr=True, lo=0, hi=100, export=None, order=True, extra=()):
    t0 = time.time(); I, n = build(kind, args, hand, minagr, lo, hi, order, extra); res, it = I.run(tlimit=tl)
    out = dict(kind=kind, args=list(args), hand=hand, rule=minagr, lo=lo, hi=hi, extra=list(extra), result=res, nodes=len(I.nodes), cuts=len(I.cuts), unverified=I.unverified, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE':
        sol = I.model['sol']; out['D'] = {'%d%d' % I.S[t]: round(v, 5) for t, v in sol[0].items()}
        out['w_types'] = sorted(([''.join(str(int(x)) for x in I.T[n][t]), round(v, 5)] for t, v in sol.get(n, {}).items()), key=lambda z: -z[1])
    if res == 'INFEASIBLE' and export and I.unverified == 0:
        p = os.path.join(HERE, 'certs', export + '.json'); I.export(p, name=export); out['cert'] = os.path.basename(p)
    open(os.path.join(HERE, 'dich.jsonl'), 'a').write(json.dumps(out) + '\n'); return out
if __name__ == '__main__':
    tl = float(sys.argv[1]); kind = sys.argv[2]; args = []; opt = dict(hand=False, minagr=True, lo=0, hi=100, export=None)
    opt['extra'] = []
    for a in sys.argv[3:]:
        if a == 'hand': opt['hand'] = True
        elif a.startswith('tree='): opt['hand'] = a[5:]
        elif '>=' in a: opt['extra'].append(a)
        elif a == 'norule': opt['minagr'] = False
        elif a.startswith('x='): opt['export'] = a[2:]
        elif a.startswith('lo='): opt['lo'] = int(a[3:])
        elif a.startswith('hi='): opt['hi'] = int(a[3:])
        else: args.append(int(a))
    r = run(kind, args, tl, **opt); print(json.dumps({k: v for k, v in r.items() if k != 'w_types'}))
    if 'w_types' in r: print('   w types:', ' '.join('%s:%s' % (a, b) for a, b in r['w_types'][:30]))
