# indep.py (L-PH): INDEPENDENT re-encoding of the N-free P-cubes (does not import tl_lph / ptl / allcells).
# Variables q[i,j,a,b] ("some row has colour a under word i and b under word j", i<j), named-row
# colour variables, static Hall clauses (no CEGAR, no LP), joint (u,v,w)-types with projection clauses only.
# This is a relaxation not stronger than allcells.build, so UNSAT here re-proves the cube by different code.
#   python3 indep.py [qi ...] [hallall]     (default: all 71 cubes, each in its certified mode; results -> indep.jsonl)
# Hall clauses are imposed only on the pairs meeting {u, v, z_B} unless 'hallall' is given (weaker still).
import sys, os, json, itertools, time
from pysat.solvers import Cadical153
C = range(6); PERMS = list(itertools.permutations(C))
BS = [B for B in itertools.combinations(C, 3) if 0 in B]
def ctype(p):
    seen = set(); out = []
    for i in C:
        if i in seen: continue
        l = 0; j = i
        while j not in seen: seen.add(j); j = p[j]; l += 1
        out.append(l)
    return tuple(sorted(out, reverse=True))
FORC = [p for p in PERMS if ctype(p) in ((3, 3), (6,))]
HERE = os.path.dirname(os.path.abspath(__file__))
def cube(Q, mode, maps=False):
    Q = set(Q); nv = [0]; cl = []
    def new(): nv[0] += 1; return nv[0]
    qv = {}
    def q(i, j, a, b):
        if i > j: i, j, a, b = j, i, b, a
        if (i, j, a, b) not in qv: qv[(i, j, a, b)] = new()
        return qv[(i, j, a, b)]
    splitsQ = [B for B in BS if all((a in B) == (b in B) for a, b in Q) or all((a in B) != (b in B) for a, b in Q)]
    words = ['u', 'v'] + ['z%d' % k for k in range(len(splitsQ))]
    core = list(range(len(words)))
    rows = []     # (row id, cover word index or None per colour)
    rv = {}
    def r(x, i, c):
        if (x, i, c) not in rv: rv[(x, i, c)] = new()
        return rv[(x, i, c)]
    cover = []
    for x, (a, b) in enumerate(sorted(Q)):
        for c in C:
            if c in (a, b): continue
            words.append('t%d%d_%d' % (a, b, c)); cover.append((x, len(words) - 1, c))
        rows.append((x, a, b))
    m = len(words)
    # support of D_uv
    for a in C:
        for b in C: cl.append([q(0, 1, a, b)] if (a, b) in Q else [-q(0, 1, a, b)])
    # marginals + Hall for every pair
    hall = []
    for s in range(1, 6):
        for A in itertools.combinations(C, s):
            if 0 not in A: continue
            for Cc in itertools.combinations(C, s):
                hall.append(([(a, b) for a in A for b in C if b not in Cc], [(a, b) for a in C if a not in A for b in Cc]))
    for i, j in itertools.combinations(range(m), 2):
        for a in C: cl.append([q(i, j, a, b) for b in C]); cl.append([q(i, j, b, a) for b in C])
        if 'hallall' not in mode and i not in core: continue      # default: Hall clauses only for pairs meeting {u, v, z_B}
        for m1, m2 in hall:
            l1 = [q(i, j, a, b) for a, b in m1]; l2 = [q(i, j, a, b) for a, b in m2]
            for x in l1: cl.append([-x] + l2)
            for x in l2: cl.append([-x] + l1)
    # RF
    for i, j, l in itertools.combinations(range(m), 3):
        if 'rfcore' in mode and not ({i, j, l} & set(core)): continue
        for a, b, c, d, e, f in PERMS: cl.append([-q(i, l, a, f), -q(i, j, b, c), -q(j, l, d, e)])
    # non-split witnesses
    for k, B in enumerate(splitsQ):
        z = 2 + k
        if 'noviol' in mode: continue          # validation only: omit the non-split witness clauses
        cl.append([q(0, z, a, b) for a in C for b in C if (a in B) != (b in B)])
        cl.append([q(0, z, a, b) for a in C for b in C if (a in B) == (b in B)])
    # named rows
    for x, a, b in rows:
        for i in range(m):
            cl.append([r(x, i, c) for c in C])
            for c, d in itertools.combinations(C, 2): cl.append([-r(x, i, c), -r(x, i, d)])
        cl.append([r(x, 0, a)]); cl.append([r(x, 1, b)])
        for i, j in itertools.combinations(range(m), 2):
            for c in C:
                for d in C: cl.append([-r(x, i, c), -r(x, j, d), q(i, j, c, d)])
    for x, t, c in cover: cl.append([r(x, t, c)])
    # triple scopes (u, v, w) for every other word w: joint types with exact projections onto the three pairs
    tvs = {}
    if 'notri' not in mode:
        for w in range(2, m):
            if w in core and len(core) != 3: continue
            tv = {(a, b, c): new() for a in C for b in C for c in C}; tvs[w] = tv
            for (a, b, c), t_ in tv.items(): cl.append([-t_, q(0, 1, a, b)]); cl.append([-t_, q(0, w, a, c)]); cl.append([-t_, q(1, w, b, c)])
            for a in C:
                for b in C:
                    cl.append([-q(0, 1, a, b)] + [tv[(a, b, c)] for c in C])
                    cl.append([-q(0, w, a, b)] + [tv[(a, c, b)] for c in C])
                    cl.append([-q(1, w, a, b)] + [tv[(c, a, b)] for c in C])
            for x, a, b in rows:
                for c in C: cl.append([-r(x, w, c), tv[(a, b, c)]])
    # case-P hypotheses
    for i, j in itertools.combinations(range(m), 2):
        if not (('pall' in mode) or ('pcore' in mode and i in core) or ('puv' in mode and i in (0, 1))): continue
        es = {}
        for B in BS:
            for o in (1, -1):
                e = new(); es[(B, o)] = e
                for a in C:
                    for b in C:
                        if ((a in B) == (b in B)) != (o == 1): cl.append([-e, -q(i, j, a, b)])
        if 'two' in mode:
            for B in BS: cl.append([e for (B2, o), e in es.items() if B2 != B])
        else: cl.append(list(es.values()))
        if 'nonf' not in mode:
            for p in FORC: cl.append([-q(i, j, a, p[a]) for a in C])
    if maps: return cl, nv[0], m, dict(q=qv, r=rv, tv=tvs, words=words, rows=rows, cover=cover, splits=splitsQ)
    return cl, nv[0], m
if __name__ == '__main__':
    L = [set(map(tuple, Q)) for Q in json.load(open(os.path.join(HERE, 'psupp.json')))]
    def mode_of(qi):
        nB = len([B for B in BS if all((a in B) == (b in B) for a, b in L[qi]) or all((a in B) != (b in B) for a, b in L[qi])])
        if nB == 1: return ['pcore', 'rfcore'] if qi == 21 else ['puv', 'rfcore']
        return (['pall', 'two', 'rfcore'] if qi in (1, 5, 7) else ['puv', 'two', 'rfcore']) if nB < 10 else None
    args = sys.argv[1:]
    qis = [int(a) for a in args if a.isdigit()] or [q for q in sorted(range(len(L)), key=lambda q: len(L[q])) if mode_of(q)]
    extra = [a for a in args if not a.isdigit()]
    fn = os.path.join(HERE, 'indep.jsonl')
    done = {json.loads(l)['qi'] for l in open(fn) if json.loads(l)['res'] == 'UNSAT'} if os.path.exists(fn) else set()
    for qi in qis:
        if qi in done: continue
        mode = mode_of(qi) + extra
        t0 = time.time(); cl, nv, m = cube(L[qi], mode)
        S = Cadical153(bootstrap_with=cl); res = S.solve(); S.delete()
        rec = dict(qi=qi, mode=','.join(mode), words=m, vars=nv, clauses=len(cl), res='SAT' if res else 'UNSAT', s=round(time.time() - t0, 1))
        open(fn, 'a').write(json.dumps(rec) + '\n'); print('indep', rec, flush=True); del cl
