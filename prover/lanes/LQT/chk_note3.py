#!/usr/bin/env python3
"""chk_note3.py (L-QT): independent checks of NOTE2 Lemma T and NOTE3 section 2 (Lemma NP4).  Own code (no import of near.py).
 1. Lemma T at type level for all 720 colour orders: the six values are the six colours; rows/words are forced distinct.
 2. Lemma T on random word triples (brute-force hexagon search on rows).
 3. NP4 Step 2: for each of the 400 combinations (B, mode, B', mode') an LP decides whether some D with the 4-leaf-star-with-centre
    support (D > 0 on S, line sums 1) and 2n <= theta admits a balanced word w with w in X(p) & Y(q) on every class (p,q).
    Expected: exactly 12 combinations, {c,d} = {0,5}, modes equal, (a,b),(e,f) a pairing of the leaves.
    Also the identity (E) is checked symbolically on random integer matrices with constant line sums.
 4. Step 3: for the 6 flip/flip combinations the allowed sets on Q_a / P_a and A_b are as stated, and the hexagon with u, v is rainbow.
 5. Step 4: for the 6 same/same combinations the forced values on A_0, A_5 and the leaf classes.
 6. The numeric bound: max of 2t(1 + 1/(1-x) + 1/(1-y)) over the true region of (x,y) = (n_a,n_b)/k at t = 0.16, and the exact threshold.
"""
import itertools, random, json
import numpy as np
from scipy.optimize import linprog
C = range(6); ALL = frozenset(C)
out = {}
# ---- 1
ok = True
for (g1, c1, g2, c2, g3, c3) in itertools.permutations(C):
    # w1: x1 -> c1, x3 -> g3 ; w2: x2 -> c2, x1 -> g1 ; w3: x3 -> c3, x2 -> g2.  hexagon p=w1 (x=x3,y=x1), q=w2 (y=x1,z=x2), s=w3 (z=x2,x=x3)
    six = [g3, c1, g1, c2, g2, c3]; ok &= sorted(six) == list(C)
    # rows distinct: x1=x3 would need c1=g3, x1=x2: g1=c2, x2=x3: g2=c3 ; words distinct: w1=w2: c1=g1 at x1, w2=w3: c2=g2, w1=w3: g3=c3
    ok &= c1 != g3 and g1 != c2 and g2 != c3 and c1 != g1 and c2 != g2 and c3 != g3
out['lemmaT_type_level_720_orders'] = ok
# ---- 2
def hexagon(p, q, s):
    N = len(p)
    for x in range(N):
        for y in range(N):
            for z in range(N):
                if len({p[x], p[y], q[y], q[z], s[z], s[x]}) == 6: return True
    return False
rnd = random.Random(811); found = 0; bad = 0
while found < 300:
    N = 6; ws = [tuple(rnd.sample(range(6), 6)) for _ in range(3)]          # balanced words, k = 1
    for (g1, c1, g2, c2, g3, c3) in itertools.permutations(C):
        hit = False
        for x1 in range(N):
            for x2 in range(N):
                for x3 in range(N):
                    w1, w2, w3 = ws
                    if w1[x1] == c1 and w2[x2] == c2 and w3[x3] == c3 and w1[x3] == g3 and w3[x2] == g2 and w2[x1] == g1: hit = True
        if hit:
            found += 1; bad += not hexagon(*ws); break
out['lemmaT_random_triples'] = dict(configurations=found, without_hexagon=bad)
# ---- 3
S = [(0, 0), (5, 5)] + [(l, l) for l in (1, 2, 3, 4)] + [(0, l) for l in (1, 2, 3, 4)] + [(l, 0) for l in (1, 2, 3, 4)]
SPL = [frozenset(c) for c in itertools.combinations(C, 3) if 0 in c]
def side(B, mode, p):
    s = B if p in B else ALL - B
    return s if mode == 0 else ALL - s
def lp_possible(B, m, B2, m2, theta):
    al = {s: side(B, m, s[0]) & side(B2, m2, s[1]) for s in S}
    if any(not a for a in al.values()): return False
    var = {}
    for s in S: var[('D', s)] = len(var)
    for s in S:
        for c in al[s]: var[('f', s, c)] = len(var)
    nv = len(var) + 1; EPS = nv - 1                     # last variable: eps (maximised), D >= eps
    Aeq, beq, Aub, bub = [], [], [], []
    for a in C:
        r = np.zeros(nv); r2 = np.zeros(nv)
        for s in S:
            if s[0] == a: r[var[('D', s)]] = 1
            if s[1] == a: r2[var[('D', s)]] = 1
        Aeq += [r, r2]; beq += [1, 1]
    for s in S:
        r = np.zeros(nv); r[var[('D', s)]] = -1
        for c in al[s]: r[var[('f', s, c)]] = 1
        Aeq.append(r); beq.append(0)
        r = np.zeros(nv); r[EPS] = 1; r[var[('D', s)]] = -1; Aub.append(r); bub.append(0)
    for c in C:
        r = np.zeros(nv)
        for s in S:
            if c in al[s]: r[var[('f', s, c)]] = 1
        Aeq.append(r); beq.append(1)
    r = np.zeros(nv)
    for s in S:
        if s[0] != s[1]: r[var[('D', s)]] = 1          # delta = 2n <= theta
    Aub.append(r); bub.append(theta)
    cost = np.zeros(nv); cost[EPS] = -1
    res = linprog(cost, A_ub=np.array(Aub), b_ub=bub, A_eq=np.array(Aeq), b_eq=beq, bounds=[(0, None)] * nv, method='highs')
    return res.status == 0 and res.x[EPS] > 1e-7
res3 = {}
for theta in (0.25, 0.5, 0.99, 1.0, 1.5, 2.0):
    poss = [(B, m, B2, m2) for B in SPL for m in (0, 1) for B2 in SPL for m2 in (0, 1) if lp_possible(B, m, B2, m2, theta)]
    desc = []
    good = True
    for B, m, B2, m2 in poss:
        Bn, B2n = B, B2
        if len(Bn & B2n) != 2: B2n = ALL - B2n
        ab = Bn & B2n; c = next(iter(Bn - ab)) if len(ab) == 2 else None; d = next(iter(B2n - ab)) if len(ab) == 2 else None
        good &= len(ab) == 2 and {c, d} == {0, 5} and m == m2
        desc.append((sorted(B), m, sorted(B2), m2))
    res3[theta] = dict(count=len(poss), all_of_the_stated_form=good)
out['np4_step2_possible_combinations_by_theta(delta<=theta*k)'] = res3
# identity (E): for integer matrices with constant line sums, D(BxB') = 2k  <=>  (E)
bad = 0
for _ in range(2000):
    k = 12; perm = [rnd.sample(range(6), 6) for _ in range(k)]; D = np.zeros((6, 6), dtype=int)
    for p in perm:
        for a in C: D[a, p[a]] += 1                    # sum of permutation matrices: line sums k
    a, b, c, d, e, f = rnd.sample(range(6), 6)
    lhs = D[c, a] + D[c, b] + D[c, d]; rhs = D[a, c] + D[a, e] + D[a, f] + D[b, c] + D[b, e] + D[b, f]
    BB = sum(D[x, y] for x in (a, b, c) for y in (a, b, d)); CC = sum(D[x, y] for x in (d, e, f) for y in (c, e, f))
    bad += ((BB == 2 * k) != (lhs == rhs)) + (BB != CC)
out['np4_identity_E_and_flipflip_equivalence_violations'] = bad
# ---- 4, 5
st3 = True; st4 = True
for pair in itertools.combinations((1, 2, 3, 4), 2):
    a, b = pair; e, f = [l for l in (1, 2, 3, 4) if l not in pair]
    for (c, d) in ((0, 5), (5, 0)):
        B = frozenset((a, b, c)); B2 = frozenset((a, b, d))
        # flip/flip
        al = lambda p, q: side(B, 1, p) & side(B2, 1, q)
        for (aa, bb) in ((a, b), (b, a)):
            if c == 0:            # x in Q_aa (u = aa, v = 0), z in A_bb, y in P_e / P_f (u = 0, v = e/f)
                st3 &= al(aa, 0) == {5} and al(bb, bb) == {e, f}
                for sz, vy in ((f, e), (e, f)): st3 &= sorted([aa, 0, vy, bb, sz, 5]) == list(C)        # u(x),u(y),v(y),v(z),s(z),s(x)
            else:                 # u and v exchanged: x in P_aa (u = 0, v = aa), y in Q_e / Q_f
                st3 &= al(0, aa) == {5} and al(bb, bb) == {e, f}
                for sz, uy in ((f, e), (e, f)): st3 &= sorted([aa, 0, uy, bb, sz, 5]) == list(C)        # v(x),v(y),u(y),u(z),s(z),s(x)
        # same/same
        al = lambda p, q: side(B, 0, p) & side(B2, 0, q)
        st4 &= al(0, 0) == {0} and al(5, 5) == {5} and al(a, a) == {a, b} == al(b, b) and al(e, e) == {e, f} == al(f, f)
out['np4_step3_allowed_sets_and_hexagons'] = st3; out['np4_step4_forced_values'] = st4
# ---- 6: region of (x, y) = (n_a, n_b)/k with n_a <= n_b <= n_e, n_f, all four summing to t:  0 <= x <= y <= (t - x)/3
def F(t, x, y): return 2 * t * (1 + 1 / (1 - x) + 1 / (1 - y))
t = 0.16; best = max((F(t, x, y), x, y) for x in np.linspace(0, t / 4, 401) for y in np.linspace(0, t / 3, 401) if x <= y <= (t - x) / 3 + 1e-12)
out['np4_bound_at_t=0.16'] = dict(max_over_true_region=round(best[0], 6), at=(round(best[1], 5), round(best[2], 5)), note_formula=round(2 * t * (1 + 2 / (1 - t / 4)), 6),
                                   max_if_only_the_two_stated_constraints_were_used=round(max(F(t, x, y) for x in np.linspace(0, t / 2, 801) for y in np.linspace(0, t / 3, 401) if x <= y and x + y <= t / 2 + 1e-12), 6))
lo, hi = 0.1, 0.3
for _ in range(60):
    mid = (lo + hi) / 2
    if 2 * mid * (1 + 2 / (1 - mid / 4)) < 1: lo = mid
    else: hi = mid
out['np4_exact_threshold_t'] = round(lo, 6)
print(json.dumps(out, indent=1, default=lambda o: o.item() if hasattr(o, "item") else str(o)))
