#!/usr/bin/env python3
"""fam_inv.py (L-QT, round 3): hypothesis tests by added constraints on role instances (stage syntax of fam_ladder.py).
 Leaf rows of leaf l: U_l = rows (u,v) = (0,l), V_l = rows (l,0), n_l rows each.  For a word w put  gain_l(w) = #{rows of U_l u V_l with w = l} - n_l.
 Constraint tokens (applied to EVERY role word unless a word filter is given):
   N<l>      "neutral on leaf l":  w in {0,l} on every row of U_l u V_l and gain_l(w) = 0        (leaf l gives no resource)
   R<l>      "row-wise in {0,l}" on leaf l only (gain free)
   G<l>le<t> gain_l(w) <= t  and w in {0,l} on the leaf rows          Z: w(centre rows) = 0  (centre untouched)
   T<l>le<t> dist_l(w) + dist_a(w) <= t for role words of leaf colour a != l, where dist_m(w) = the smaller of the numbers of rows of U_m u V_m
             on which w differs from u, resp. from v (distance to the nearer of the two pure modes on leaf m)
   Q<l>le<t> gain_l(w) <= t only (other colours allowed)               O<l>le<t>: at most t rows of U_l u V_l carry a colour outside {0,l}
 Word filter suffix '@P' / '@A1' / '@C': only the role words of that class;  '@c2': only role words of colour 2;  '@!c2': all but those.
   python3 fam_inv.py TMO VARIANT 'c;n1,n2,n3,n4' STAGES 'TOKENS' ['TOKENS' ...]      (TOKENS: space separated; '-' = no constraint)
 UNSAT answers: DRAT proof checked.  SAT answers: brute-force checked (demands, balance, table, hexagons) AND the added constraint re-checked on the words."""
import sys, os, json, fam, fam_bf, fam_ladder
from pysat.card import CardEnc, EncType
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'fam_inv.jsonl')
names = {(0, 0): 'C', (5, 5): 'P'}
def nm(cell): return names.get(cell) or ('A%d' % cell[0] if cell[0] == cell[1] else ('U%d' % cell[1] if cell[0] == 0 else 'V%d' % cell[0]))
def skip(flt, rq):
    """word filter: 'P', 'A1', 'C' = role class;  'c2' = role colour 2;  '!c2' = role colour other than 2."""
    if not flt: return False
    if flt.startswith('!c'): return rq[1] == int(flt[2:])
    if flt[0] == 'c': return rq[1] != int(flt[1:])
    return nm(tuple(rq[0])) != flt
def parse(tok):
    flt = None
    if '@' in tok: tok, flt = tok.split('@')
    if tok == 'Z': return ('Z', None, None, flt)
    if tok[0] in 'NR': return (tok[0], int(tok[1:]), None, flt)
    l, t = tok[1:].split('le'); return (tok[0], int(l), int(t), flt)
def make_hook(Q, toks):
    def hook(E):
        cl = []; N = E.N; u, v = E.u, E.v
        for kind, l, t, flt in toks:
            for j, rq in enumerate(Q):
                if skip(flt, rq): continue
                if kind == 'Z':
                    for y in range(N):
                        if (u[y], v[y]) == (0, 0): cl.append([E.X(j, y, 0)])
                    continue
                if kind == 'T':        # dist_l(w) + dist_a(w) <= t, a = the role colour of w (only for role words whose colour is a leaf other than l)
                    a = rq[1]
                    if a in (0, 5, l): continue
                    mis = []
                    for lf in (l, a):
                        mu = E.vp.id(('mode', j, lf))
                        for y in range(N):
                            if (u[y], v[y]) in ((0, lf), (lf, 0)):
                                mv = E.vp.id(('mis', j, y)); mis.append(mv); cl.append([-mu, E.X(j, y, u[y]), mv]); cl.append([mu, E.X(j, y, v[y]), mv])
                    cl.extend(CardEnc.atmost(lits=mis, bound=t, vpool=E.vp, encoding=EncType.seqcounter).clauses); continue
                rows = [y for y in range(N) if (u[y], v[y]) in ((0, l), (l, 0))]; nl = len(rows) // 2; lits = [E.X(j, y, l) for y in rows]
                if kind == 'Q': cl.extend(CardEnc.atmost(lits=lits, bound=min(nl + t, 2 * nl), vpool=E.vp, encoding=EncType.seqcounter).clauses); continue
                if kind == 'O':
                    oth = []
                    for y in rows:
                        o = E.vp.id(('oth', j, y)); oth.append(o); cl.append([E.X(j, y, 0), E.X(j, y, l), o])
                    cl.extend(CardEnc.atmost(lits=oth, bound=t, vpool=E.vp, encoding=EncType.seqcounter).clauses); continue
                for y in rows: cl.append([E.X(j, y, 0), E.X(j, y, l)])
                if kind == 'N': cl.extend(CardEnc.equals(lits=lits, bound=nl, vpool=E.vp, encoding=EncType.seqcounter).clauses)
                if kind == 'G': cl.extend(CardEnc.atmost(lits=lits, bound=min(nl + t, 2 * nl), vpool=E.vp, encoding=EncType.seqcounter).clauses)
        return cl
    return hook
def holds(words, D, Q, toks):
    u, v, k = fam.layout(D); N = len(u)
    for kind, l, t, flt in toks:
        for j, rq in enumerate(Q):
            if skip(flt, rq): continue
            w = [int(ch) for ch in words[2 + j]]
            if kind == 'Z':
                if any(w[y] != 0 for y in range(N) if (u[y], v[y]) == (0, 0)): return False
                continue
            if kind == 'T':
                a = rq[1]
                if a in (0, 5, l): continue
                tot = 0
                for lf in (l, a):
                    ys = [y for y in range(N) if (u[y], v[y]) in ((0, lf), (lf, 0))]; tot += min(sum(1 for y in ys if w[y] != u[y]), sum(1 for y in ys if w[y] != v[y]))
                if tot > t: return False
                continue
            rows = [y for y in range(N) if (u[y], v[y]) in ((0, l), (l, 0))]; nl = len(rows) // 2; g = sum(1 for y in rows if w[y] == l) - nl
            if kind == 'Q':
                if g > t: return False
                continue
            if kind == 'O':
                if sum(1 for y in rows if w[y] not in (0, l)) > t: return False
                continue
            if any(w[y] not in (0, l) for y in rows) or (kind == 'N' and g != 0) or (kind == 'G' and g > t): return False
    return True
if __name__ == '__main__':
    tmo = int(sys.argv[1]); var = sys.argv[2]; c, ls = sys.argv[3].split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]; D = fam.star(c, leaves); Q = []
    for s in sys.argv[4].split(','): Q += fam_ladder.reqs_of(D, s)
    for spec in sys.argv[5:]:
        toks = [] if spec == '-' else [parse(t) for t in spec.split()]
        r = fam.run(D, len(Q), var, 'req', Q, tmo=tmo, proof=True, rowsym=False, hook=make_hook(Q, toks))
        out = dict(centre=c, leaves=leaves, N=r['N'], variant=var, stages=sys.argv[4], constraint=spec, words=len(Q), result=r['result'], solve_sec=r['solve_sec'], header=r.get('header'), header_ok=r.get('header_ok'), cnf_md5=r.get('cnf_md5'), check=r.get('check'))
        if 'words' in r: out['bf'] = fam_bf.full_check(r['words'], D, var, Q, 'req')['ok'] and holds(r['words'], D, Q, toks); out['model'] = r['words']
        open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: x for k, x in out.items() if k not in ('model', 'header', 'cnf_md5', 'header_ok')}), flush=True)
