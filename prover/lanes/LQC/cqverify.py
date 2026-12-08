#!/usr/bin/env python3
"""cqverify.py (L-QC): INDEPENDENT verifier for the universal depth-1 instance and its cube kills (CPROOF.md).
Pure Python, exact integers, no import from the engine (cq.py) and no numpy.

  python3 cqverify.py CERT.json [outdir] [--timeout=SEC] [--nodrat] [--keep]

CERT.json:
  cuts    : list of BASE cuts, each  {beta:[6], gamma:[6], zeta:[[cell, int], ...], nodes:[{m:[a,b,c], alpha:[36], y:[6], z, wu, wv}, ...]}
            (cell = 6a+b; alpha is indexed by cell)
  clauses : list of [k, pi, sw]: "the image of base cut k under the colour permutation pi (list of 6) and, if sw = 1, the exchange
            of u and v".  The verifier applies (pi, sw) to the MULTIPLIERS and verifies the image as an ordinary cut.
  cubes   : list of {pos:[cells], neg:[cells]}  (partial assignments of the 36 support variables)
  design  : absent (depth 1, CPROOF sections 1-3) or "RG" (round 2: the 60 join nodes of CPROOF section 9 are added to the CNF;
            a cut may then carry  joins:[{j:[a,c1,c2], a1:[216], a2:[216], z, w}, ...])
            or "RGL" / "S" / "SP" (design RG plus the conditional words of CPROOF section 10, key set by the flag: a node may then be named
            m:["c",a,c,g,c3] (the node (u,v,q) of the conditional word q) and a join j:["c",a,c,g,c3] (the node (u,v,p,q),
            p = w_(a,a,c); a1 lives on the types of p, a2 on the types of q))
  expect  : optional list (parallel to `clauses`) of the clauses the engine used, in the common variable numbering; the
            verifier asserts that the clause it derives is the same SET of literals (consistency check; its own clause is used).
What is checked
  1. every cut image: sign conditions, c_lambda >= 0, (Z > 0 or c_lambda > 0); g recomputed on the 36 cells and on the 216 types
     of every node used; the clause of CPROOF section 2 is written from these numbers alone;
  2. the base CNF of the universal instance is rebuilt from the definitions (rainbow hexagon, sc masks, presence, requirement);
  3. CNF = base + cut clauses + (t_1 v ... v t_B) + {-t_i v literal : literal in cube_i};  UNSAT  <=>  every cube is refuted;
  4. CaDiCaL (DRAT proof) and drat-trim; one JSON record (md5, header, clause count of the file, results).
"""
import sys, json, itertools, hashlib, subprocess, os, time

CADICAL = os.environ.get('CADICAL', '/home/user/erdos811-workspace/solvers/cadical/build/cadical')
DRATTRIM = os.environ.get('DRATTRIM', '/home/user/erdos811-workspace/solvers/drat-trim/drat-trim')
COL = range(6)
WLIST = [(a, b, c) for a in COL for b in COL for c in COL if c not in (a, b)]
WNUM = {w: i for i, w in enumerate(WLIST)}
assert len(WLIST) == 150
NVARS = 36 + 150 * 330


# ---- variable numbering (the convention stated in CPROOF section 3)
def v_s(a, b): return 1 + 6 * a + b
def v_base(w): return 37 + 330 * WNUM[w] if w in WNUM else NVARS2 + 1 + 330 * CNUM[w]      # second case: conditional word (section 10)
def v_P(w, x, z): return v_base(w) + 6 * x + z                 # (x,z) allowed in supp D_{u,w}
def v_R(w, y, z): return v_base(w) + 36 + 6 * y + z            # (y,z) allowed in supp D_{v,w}
def v_G(w, side): return v_base(w) + 72 + side                 # side 0: agr(u,w) >= agr(u,v);  side 1: agr(v,w) >= agr(u,v)
def v_sel(w, side, k): return v_base(w) + 74 + 20 * side + k
def v_A(w, x, y, z): return v_base(w) + 114 + 36 * x + 6 * y + z


def sc_masks():
    out = []
    for B in itertools.combinations(COL, 3):
        if 0 not in B: continue
        out.append({(a, b) for a in COL for b in COL if (a in B) == (b in B)})
        out.append({(a, b) for a in COL for b in COL if (a in B) != (b in B)})
    assert len(out) == 20
    return out


def base_cnf():
    cl = []; masks = sc_masks()
    for w in WLIST:
        a, b, c = w
        # rainbow hexagon on the words u, v, w: one row for each pair of words, six distinct colours
        #   row of (u,w): u = c1, w = c6;   row of (u,v): u = c2, v = c3;   row of (v,w): v = c4, w = c5
        for (c1, c2, c3, c4, c5, c6) in itertools.permutations(COL):
            cl.append([-v_P(w, c1, c6), -v_s(c2, c3), -v_R(w, c4, c5)])
        # rule of record for the pairs (u,w) and (v,w): agreement >= agr(u,v), or the pair is sc (inside one of the 20 masks);
        # only claimed when the word exists (s(a,b))
        for side in (0, 1):
            cl.append([v_G(w, side)] + [v_sel(w, side, k) for k in range(20)] + [-v_s(a, b)])
            for k, M in enumerate(masks):
                for x in COL:
                    for z in COL:
                        if (x, z) not in M: cl.append([-v_sel(w, side, k), -(v_P(w, x, z) if side == 0 else v_R(w, x, z))])
        # presence of a row type implies its three pair projections
        for x in COL:
            for y in COL:
                for z in COL:
                    A = v_A(w, x, y, z); cl.append([-A, v_P(w, x, z)]); cl.append([-A, v_R(w, y, z)]); cl.append([-A, v_s(x, y)])
        # requirement: w covers a row of type (a,b) in colour c (when such rows exist)
        cl.append([v_A(w, a, b, c), -v_s(a, b)])
    return cl


# ---- round 2: join nodes of design RG (CPROOF section 9).  Only used when the certificate says design = "RG".
JLIST = [(a, c1, c2) for a in COL for c1 in COL for c2 in COL if c1 < c2 and a != c1 and a != c2]
JNUM = {j: i for i, j in enumerate(JLIST)}
assert len(JLIST) == 60
NVARS2 = NVARS + 60 * 1353
def vj_base(j): return NVARS + 1 + 1353 * JNUM[j] if j in JNUM else NVARS2 + 1 + 330 * len(CLIST) + 1353 * CNUM[j]
def v_Q12(j, z1, z2): return vj_base(j) + 6 * z1 + z2          # (z1,z2) allowed in supp D_{w1,w2}
def v_G12(j): return vj_base(j) + 36                          # agr(w1,w2) >= agr(u,v)
def v_sel12(j, k): return vj_base(j) + 37 + k
def v_B(j, x, y, z1, z2): return vj_base(j) + 57 + 216 * x + 36 * y + 6 * z1 + z2


def join_cnf():
    """clauses of the 60 join nodes (a; c1, c2): words u, v, w1 = w_(a,a,c1), w2 = w_(a,a,c2), chosen on one row of type (a,a)."""
    cl = []; masks = sc_masks()
    for j in JLIST:
        a, c1, c2 = j; w1 = (a, a, c1); w2 = (a, a, c2)
        # rainbow hexagon on (u, w1, w2): rows of (u,w2), (u,w1), (w1,w2); and the same with v
        for (d1, d2, d3, d4, d5, d6) in itertools.permutations(COL):
            cl.append([-v_P(w2, d1, d6), -v_P(w1, d2, d3), -v_Q12(j, d4, d5)])
        for (d1, d2, d3, d4, d5, d6) in itertools.permutations(COL):
            cl.append([-v_R(w2, d1, d6), -v_R(w1, d2, d3), -v_Q12(j, d4, d5)])
        # rule of record for the pair (w1, w2), claimed when the row (a,a) exists
        cl.append([v_G12(j)] + [v_sel12(j, k) for k in range(20)] + [-v_s(a, a)])
        for k, M in enumerate(masks):
            for x in COL:
                for z in COL:
                    if (x, z) not in M: cl.append([-v_sel12(j, k), -v_Q12(j, x, z)])
        # presence of a 4-type implies its projections
        for x in COL:
            for y in COL:
                for z1 in COL:
                    for z2 in COL:
                        B = v_B(j, x, y, z1, z2); cl.append([-B, v_A(w1, x, y, z1)]); cl.append([-B, v_A(w2, x, y, z2)]); cl.append([-B, v_Q12(j, z1, z2)])
        # requirement: the common row
        cl.append([v_B(j, a, a, c1, c2), -v_s(a, a)])
        # marginals: a present type of a label extends to a present 4-type (when the join exists)
        for x in COL:
            for y in COL:
                for z in COL:
                    cl.append([-v_A(w1, x, y, z), -v_s(a, a)] + [v_B(j, x, y, z, z2) for z2 in COL])
                    cl.append([-v_A(w2, x, y, z), -v_s(a, a)] + [v_B(j, x, y, z1, z) for z1 in COL])
    return cl


# ---- round 2: conditional words of design RGL (CPROOF section 10).  Only used when the certificate says design = "RGL".
# key ("c", a, c, g, c3): the word q chosen on a row with u = v = p = g, p = w_(a,a,c), with q = c3 there;  g not in {a,c},
# c3 not in {g,a,c}.  The node (u,v,q) uses the variable layout of a label, the node (u,v,p,q) the layout of a join.
# The key set depends on the design flag (CPROOF 10.7); every key has a != c, g != a, c3 != g, in lexicographic order:
#   "RGL": g outside {a,c} and c3 outside {g,a,c} (360 keys);  "S": g = c (150 keys);  "SP": g = c, or g outside {a,c} (750 keys)
def key_list(design):
    allk = [('c', a, c, g, c3) for a in COL for c in COL if c != a for g in COL if g != a for c3 in COL if c3 != g]
    if design == 'RGL': return [k for k in allk if k[3] not in (k[1], k[2]) and k[4] not in (k[1], k[2])]
    if design == 'S': return [k for k in allk if k[3] == k[2]]
    assert design == 'SP'; return allk
def set_keys(design):
    global CLIST, CNUM, NVARS3
    CLIST = key_list(design); CNUM = {k: i for i, k in enumerate(CLIST)}; NVARS3 = NVARS2 + len(CLIST) * (330 + 1353)
    assert len(CLIST) == {'RGL': 360, 'S': 150, 'SP': 750}[design]
set_keys('RGL')


def label_info(w):
    """(requirement type (x,y,z), negated trigger literals) of a 3-word node."""
    if w in WNUM: a, b, c = w; return (a, b, c), [-v_s(a, b)]
    _, a, c, g, c3 = w; return (g, g, c3), [-v_s(a, a), -v_A((a, a, c), g, g, g)]


def join_info(j):
    """(first word, second word, requirement type (x,y,z1,z2), negated trigger literals) of a 4-word node."""
    if j in JNUM: a, c1, c2 = j; return (a, a, c1), (a, a, c2), (a, a, c1, c2), [-v_s(a, a)]
    _, a, c, g, c3 = j; return (a, a, c), j, (g, g, g, c3), [-v_s(a, a), -v_A((a, a, c), g, g, g)]


def dedup(c):
    out = []
    for l in c:
        if l not in out: out.append(l)
    return out


def cond_cnf():
    """clauses of the 360 conditional words: the node (u,v,q) and the node (u,v,p,q).  Every existence claim (rule of record,
    requirement, marginals) carries the negated trigger  -s(a,a), -A_p(g,g,g)."""
    cl = []; masks = sc_masks()
    for k in CLIST:
        (rx, ry, rz), trig = label_info(k); p, q_, (qx, qy, q1, q2), trig2 = join_info(k); assert q_ == k and trig2 == trig
        # --- node (u, v, q)
        for (c1, c2, c3, c4, c5, c6) in itertools.permutations(COL):
            cl.append([-v_P(k, c1, c6), -v_s(c2, c3), -v_R(k, c4, c5)])
        for side in (0, 1):
            cl.append([v_G(k, side)] + [v_sel(k, side, i) for i in range(20)] + trig)
            for i, M in enumerate(masks):
                for x in COL:
                    for z in COL:
                        if (x, z) not in M: cl.append([-v_sel(k, side, i), -(v_P(k, x, z) if side == 0 else v_R(k, x, z))])
        for x in COL:
            for y in COL:
                for z in COL:
                    A = v_A(k, x, y, z); cl.append([-A, v_P(k, x, z)]); cl.append([-A, v_R(k, y, z)]); cl.append([-A, v_s(x, y)])
        cl.append([v_A(k, rx, ry, rz)] + trig)
        # --- node (u, v, p, q): rainbow hexagons on (u,p,q) and (v,p,q), rule of record for (p,q), presence, requirement, marginals
        for (d1, d2, d3, d4, d5, d6) in itertools.permutations(COL):
            cl.append([-v_P(k, d1, d6), -v_P(p, d2, d3), -v_Q12(k, d4, d5)])
        for (d1, d2, d3, d4, d5, d6) in itertools.permutations(COL):
            cl.append([-v_R(k, d1, d6), -v_R(p, d2, d3), -v_Q12(k, d4, d5)])
        cl.append([v_G12(k)] + [v_sel12(k, i) for i in range(20)] + trig)
        for i, M in enumerate(masks):
            for x in COL:
                for z in COL:
                    if (x, z) not in M: cl.append([-v_sel12(k, i), -v_Q12(k, x, z)])
        for x in COL:
            for y in COL:
                for z1 in COL:
                    for z2 in COL:
                        B = v_B(k, x, y, z1, z2); cl.append([-B, v_A(p, x, y, z1)]); cl.append([-B, v_A(k, x, y, z2)]); cl.append([-B, v_Q12(k, z1, z2)])
        cl.append([v_B(k, qx, qy, q1, q2)] + trig)
        for x in COL:
            for y in COL:
                for z in COL:
                    cl.append(dedup([-v_A(p, x, y, z)] + trig + [v_B(k, x, y, z, z2) for z2 in COL]))
                    cl.append(dedup([-v_A(k, x, y, z)] + trig + [v_B(k, x, y, z1, z) for z1 in COL]))
    return cl


def image(cut, pi, sw):
    """image of the multipliers under the colour permutation pi and (sw) the exchange of u and v."""
    assert sorted(pi) == list(COL) and sw in (0, 1)
    def cimg(s):
        a, b = s // 6, s % 6
        return 6 * pi[b] + pi[a] if sw else 6 * pi[a] + pi[b]
    b, g = (cut['gamma'], cut['beta']) if sw else (cut['beta'], cut['gamma'])
    b2 = [0] * 6; g2 = [0] * 6
    for a in COL: b2[pi[a]] = b[a]; g2[pi[a]] = g[a]
    out = dict(beta=b2, gamma=g2, zeta=[[cimg(s), v] for s, v in cut['zeta']], nodes=[])
    for e in cut['nodes']:
        al = [0] * 36; y = [0] * 6
        for s in range(36): al[cimg(s)] = e['alpha'][s]
        for x in COL: y[pi[x]] = e['y'][x]
        if e['m'][0] == 'c': m2 = ['c'] + [pi[x] for x in e['m'][1:]]           # conditional word: the four colours are permuted
        else: a, b_, c = e['m']; m2 = [pi[b_], pi[a], pi[c]] if sw else [pi[a], pi[b_], pi[c]]
        out['nodes'].append(dict(m=m2, alpha=al, y=y, z=e['z'], wu=e['wv'] if sw else e['wu'], wv=e['wu'] if sw else e['wv']))
    if cut.get('joins'):
        out['joins'] = []
        for e in cut['joins']:
            b1 = [0] * 216; b2 = [0] * 216
            for x in COL:
                for y in COL:
                    for z in COL:
                        t = 36 * x + 6 * y + z; t2 = (36 * pi[y] + 6 * pi[x] + pi[z]) if sw else (36 * pi[x] + 6 * pi[y] + pi[z])
                        b1[t2] = e['a1'][t]; b2[t2] = e['a2'][t]
            if e['j'][0] == 'c':                      # conditional join: first word p, second word q, no exchange
                out['joins'].append(dict(j=['c'] + [pi[x] for x in e['j'][1:]], a1=b1, a2=b2, z=e['z'], w=e['w'])); continue
            a, c1, c2 = e['j']; flip = pi[c1] > pi[c2]
            if flip: b1, b2 = b2, b1                  # the word with the smaller colour is the first word of the image join
            out['joins'].append(dict(j=[pi[a], min(pi[c1], pi[c2]), max(pi[c1], pi[c2])], a1=b1, a2=b2, z=e['z'], w=e['w']))
    return out


def cut_clause(cut):
    """CPROOF section 2.  Every quantity is a Python integer.  Returns the clause (sorted list of literals)."""
    beta = [int(x) for x in cut['beta']]; gamma = [int(x) for x in cut['gamma']]; assert len(beta) == 6 and len(gamma) == 6
    zeta = {}
    for s, v in cut['zeta']:
        s = int(s); v = int(v); assert 0 <= s < 36 and s not in zeta and v >= 0; zeta[s] = v
    clam = sum(beta) + sum(gamma); Z = sum(zeta.values())
    g0 = [beta[s // 6] + gamma[s % 6] + zeta.get(s, 0) for s in range(36)]
    lits = set(); seen = set()
    assert len(cut['nodes']) >= 1
    # join nodes (design RG, CPROOF 9.2): g_j = a1(x,y,z1) + a2(x,y,z2) + z [type = requirement] + w ([z1 = z2] - [x = y]);
    # the multipliers a1, a2 are SUBTRACTED from g of the two labels (coupling through the marginals of the join)
    sub = {}; seenj = set()
    for e in cut.get('joins', []):
        j = tuple(x if x == 'c' else int(x) for x in e['j']); assert (j in JNUM or j in CNUM) and j not in seenj; seenj.add(j)
        w1, w2, rq4, trig = join_info(j)
        a1 = [int(x) for x in e['a1']]; a2 = [int(x) for x in e['a2']]; zj = int(e['z']); wj = int(e['w'])
        assert len(a1) == 216 and len(a2) == 216 and zj >= 0 and wj >= 0
        Z += zj
        for w, av in ((w1, a1), (w2, a2)):
            sb = sub.setdefault(w, [0] * 216)
            for t in range(216): sb[t] += av[t]
        for x in COL:
            for yy in COL:
                for z1 in COL:
                    for z2 in COL:
                        g = a1[36 * x + 6 * yy + z1] + a2[36 * x + 6 * yy + z2] + (zj if (x, yy, z1, z2) == rq4 else 0) + wj * (int(z1 == z2) - int(x == yy))
                        if g > 0: lits.add(v_B(j, x, yy, z1, z2))
        lits.update(trig)                            # the join exists only if rows of type (a,a) exist (and, section 10, its trigger holds)
        if wj > 0: lits.add(-v_G12(j))
    for e in cut['nodes']:
        w = tuple(x if x == 'c' else int(x) for x in e['m']); assert (w in WNUM or w in CNUM) and w not in seen; seen.add(w); rq3, trig = label_info(w)
        al = [int(x) for x in e['alpha']]; y = [int(x) for x in e['y']]; z = int(e['z']); wu = int(e['wu']); wv = int(e['wv'])
        assert len(al) == 36 and len(y) == 6 and z >= 0 and wu >= 0 and wv >= 0
        clam += sum(y); Z += z; sb = sub.pop(w, None)
        for s in range(36): g0[s] -= al[s]
        for x in COL:
            for yy in COL:
                for zz in COL:
                    g = al[6 * x + yy] + y[zz] + (z if (x, yy, zz) == rq3 else 0) + wu * (int(x == zz) - int(x == yy)) + wv * (int(yy == zz) - int(x == yy))
                    if sb is not None: g -= sb[36 * x + 6 * yy + zz]
                    if g > 0: lits.add(v_A(w, x, yy, zz))
        lits.update(trig)                            # the node exists only if rows of type (a,b) exist (section 10: its trigger holds)
        if wu > 0: lits.add(-v_G(w, 0))
        if wv > 0: lits.add(-v_G(w, 1))
    for w, sb in sub.items():                         # labels of a join that carry no multipliers of their own: g = -(a1 or a2)
        lits.update(label_info(w)[1])
        for x in COL:
            for yy in COL:
                for zz in COL:
                    if -sb[36 * x + 6 * yy + zz] > 0: lits.add(v_A(w, x, yy, zz))
    assert clam >= 0 and (Z > 0 or clam > 0), 'side condition (c_lambda, Z)'
    for s in range(36):
        if g0[s] > 0: lits.add(v_s(s // 6, s % 6))   # the root may carry the positive term
        if zeta.get(s, 0) > 0: lits.add(-v_s(s // 6, s % 6))   # zeta_s D(s) >= zeta_s needs D(s) >= 1
    return sorted(lits)


def build(J, check_expect=True):
    cuts = J['cuts']; out = []; exp = J.get('expect')
    for i, (k, pi, sw) in enumerate(J['clauses']):
        cl = cut_clause(image(cuts[k], pi, sw))
        if exp is not None and check_expect: assert sorted(exp[i]) == cl, 'clause %d: the engine clause differs from the clause derived from the multipliers' % i
        out.append(cl)
    return out


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]; opts = [a for a in sys.argv[1:] if a.startswith('--')]
    J = json.load(open(args[0])); out = args[1] if len(args) > 1 else os.path.dirname(os.path.abspath(args[0])); tmo = 3000
    for o in opts:
        if o.startswith('--timeout='): tmo = int(o.split('=')[1])
    rgl = J.get('design') in ('RGL', 'S', 'SP'); rg = J.get('design') == 'RG' or rgl; assert J.get('design') in (None, 'RG', 'RGL', 'S', 'SP')
    if rgl: set_keys(J['design'])
    assert rg or not any(c.get('joins') for c in J['cuts']), 'join multipliers need design RG'
    assert rgl or not any(e['m'][0] == 'c' for c in J['cuts'] for e in c['nodes']) and not any(e['j'][0] == 'c' for c in J['cuts'] for e in c.get('joins', [])), 'conditional words need design RGL'
    t0 = time.time(); cl = base_cnf() + (join_cnf() if rg else []) + (cond_cnf() if rgl else []); nbase = len(cl); cutcl = build(J); seen = set()
    for c in cutcl:
        if tuple(c) not in seen: seen.add(tuple(c)); cl.append(c)
    cubes = J['cubes']; assert cubes; nv = NVARS3 if rgl else (NVARS2 if rg else NVARS); ts = []
    for cb in cubes:
        pos = [int(s) for s in cb['pos']]; neg = [int(s) for s in cb['neg']]; assert not set(pos) & set(neg) and all(0 <= s < 36 for s in pos + neg)
        nv += 1; t = nv; ts.append(t)
        for s in pos: cl.append([-t, 1 + s])
        for s in neg: cl.append([-t, -(1 + s)])
    cl.append(ts)
    base = os.path.join(out, os.path.splitext(os.path.basename(args[0]))[0]); cnf = base + '.cnf'
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    nfile = 0
    with open(cnf) as f:
        header = f.readline().strip()
        for l in f: nfile += bool(l.strip())
    h = hashlib.md5()
    with open(cnf, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''): h.update(blk)
    rec = dict(cert=os.path.basename(args[0]), name=J.get('name', ''), design=J.get('design', 'L1'), base_cuts=len(J['cuts']), cut_images_rederived=len(J['clauses']), distinct_cut_clauses=len(seen), cubes=len(cubes),
               base_clauses=nbase, header=header, file_clauses=nfile, header_ok=(header == 'p cnf %d %d' % (nv, nfile)), md5=h.hexdigest(), build_sec=round(time.time() - t0, 1))
    if '--nodrat' in opts:
        r = subprocess.run([CADICAL, '-q', cnf], capture_output=True, text=True, timeout=tmo)
        rec['result'] = ([l for l in r.stdout.split('\n') if l.startswith('s ')] or ['?'])[0]; rec['check'] = 'not run'
    else:
        proof = base + '.drat'; t1 = time.time()
        try:
            r = subprocess.run([CADICAL, '-q', '--no-binary', cnf, proof], capture_output=True, text=True, timeout=tmo)
            rec['result'] = ([l for l in r.stdout.split('\n') if l.startswith('s ')] or ['?'])[0]
        except subprocess.TimeoutExpired: rec['result'] = 'timeout'
        rec['solve_sec'] = round(time.time() - t1, 1)
        if rec['result'] == 's UNSATISFIABLE':
            t1 = time.time()
            try:
                r = subprocess.run([DRATTRIM, cnf, proof, '-t', str(tmo)], capture_output=True, timeout=tmo + 60)
                txt = r.stdout.decode('latin1').replace('\r', '\n'); ver = [l for l in txt.split('\n') if l.startswith('s ')]
                rec['check'] = ver[0] if ver else 'no verdict'
            except subprocess.TimeoutExpired: rec['check'] = 'timeout'
            rec['check_sec'] = round(time.time() - t1, 1)
        else: rec['check'] = 'n/a'
        if os.path.exists(proof): rec['proof_bytes'] = os.path.getsize(proof); os.remove(proof)
    if '--keep' not in opts and os.path.exists(cnf): os.remove(cnf)
    rec['certified'] = bool(rec['header_ok'] and rec.get('result') == 's UNSATISFIABLE' and rec.get('check') == 's VERIFIED')
    print(json.dumps(rec), flush=True)
    return rec


if __name__ == '__main__':
    main()
