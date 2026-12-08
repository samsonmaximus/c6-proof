# r45_ctrl_a.py (REF_45): SAT-direction controls of my encoder with the cut pools of record.
# (a1) every split-compatible total-support pattern is the support of a pair of the split family F_B (generic,
#      d-covering for every d, every pair sc, so the rule of record holds for every pair).  Hence NO pointing of such a
#      pattern may be refuted at any level.  Equivalent test: every sc total-support pattern I containing the standard
#      cell must be SAT with F_std, for the four standard instances, with +m (and -m).
# (a2) explicit rainbow-free families of LQB/data/models: for words p, q, s (, s2) of a family and a row x, the pointing
#      (p(x), q(x); s(x)) of supp D_pq is realised; the image in standard position must be SAT at level S (-m), and
#      at level M (+m) whenever the pairs of the configuration obey "sc or agr >= agr(p,q)".
import sys, json, glob, itertools, random, time, collections
import numpy as np
from pysat.solvers import Cadical153
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
T = L.load_tables(LQH)
t0 = time.time()
F3 = {'off': L.Std3((0, 1, 2), T['e3']['cuts_off']), 'diag': L.Std3((0, 0, 1), T['e3']['cuts_diag'])}
F4 = {'off': L.Std4((0, 1, 2, 3), T['e4']['cuts_off']), 'diag': L.Std4((0, 0, 1, 2), T['e4']['cuts_diag'])}
SOLV = {}
for std in ('off', 'diag'):
    SOLV[(3, std)] = (Cadical153(bootstrap_with=F3[std].clauses()), 109)
    SOLV[(4, std)] = (Cadical153(bootstrap_with=F4[std].clauses()), F4[std].m)
print('built', round(time.time() - t0, 1), flush=True)
def sat(words, std, mask, mpos):
    s, m = SOLV[(words, std)]
    return s.solve(assumptions=[(1 + j) if (mask >> j) & 1 else -(1 + j) for j in range(36)] + [m if mpos else -m])
out = {}
# ---------------------------------------------------------------- (a1)
def ts3():
    """3x3 0/1 matrices with total support (every 1 lies on a permutation inside the pattern), as lists of cells"""
    res = []
    for bits in range(1, 512):
        cells = {(i, j) for i in range(3) for j in range(3) if (bits >> (3 * i + j)) & 1}
        u = set()
        for p in itertools.permutations(range(3)):
            pc = {(i, p[i]) for i in range(3)}
            if pc <= cells: u |= pc
        if u == cells: res.append(sorted(cells))
    return res
TS3 = ts3()
pats = set()
for B in itertools.combinations(range(6), 3):
    if 0 not in B: continue
    Bc = tuple(c for c in range(6) if c not in B)
    for X, Y in (((B, B), (Bc, Bc)), ((B, Bc), (Bc, B))):       # block mask, anti-block mask
        for b1 in TS3:
            m1 = sum(1 << (6 * X[0][i] + X[1][j]) for i, j in b1)
            for b2 in TS3:
                pats.add(m1 | sum(1 << (6 * Y[0][i] + Y[1][j]) for i, j in b2))
pats = sorted(pats)
assert all(L.is_sc(p) for p in pats)
res = collections.Counter(); bad = []
for std, cell in (('off', 1), ('diag', 0)):
    sub = [p for p in pats if (p >> cell) & 1]
    for words in (3, 4):
        for mpos in (True, False):
            k = 0
            for p in sub:
                if sat(words, std, p, mpos): k += 1
                else: bad.append((words, std, mpos, p))
            res['%d-word %s %s' % (words, std, '+m' if mpos else '-m')] = (k, len(sub))
            print('a1', words, std, mpos, k, len(sub), round(time.time() - t0, 1), flush=True)
out['a1'] = dict(sc_total_support_patterns=len(pats), ts3=len(TS3), sat_of=res, refuted=bad)
# ---------------------------------------------------------------- (a2)
random.seed(45)
def supp(p, q):
    m = 0
    for x in range(len(p)): m |= 1 << (6 * p[x] + q[x])
    return m
def generic3(sa, sb, sc_):
    """sa = supp D_pq, sb = supp D_ps, sc_ = supp D_qs: no three cells with six distinct colours"""
    A = [(i // 6, i % 6) for i in range(36) if (sa >> i) & 1]; Bq = [(i // 6, i % 6) for i in range(36) if (sb >> i) & 1]
    Cq = [(i // 6, i % 6) for i in range(36) if (sc_ >> i) & 1]
    for (b, c) in A:
        if b == c: continue
        for (a, f) in Bq:
            if len({a, f, b, c}) < 4: continue
            for (d, e) in Cq:
                if len({a, f, b, c, d, e}) == 6: return False
    return True
agr = lambda p, q: sum(1 for x in range(len(p)) if p[x] == q[x])
stats = collections.Counter(); bad2 = []; nfam = 0; famlog = []
for fn in sorted(glob.glob(ROOT + '/prover/lanes/LQB/data/models/*.json')):
    o = json.load(open(fn))
    if 'words' not in o: stats['files_without_words'] += 1; continue
    W = [tuple(int(ch) for ch in w) for w in o['words']]; N = len(W[0])
    W = sorted(set(W)); nw = len(W)
    if nw < 3: stats['families_with_less_than_3_words'] += 1; continue
    if not all(len(w) == N and all(w.count(c) * 6 == N for c in range(6)) for w in W): stats['families_not_balanced'] += 1; continue
    SUP = {(i, j): supp(W[i], W[j]) for i in range(nw) for j in range(nw) if i != j}
    # genericity of the whole family, my own check
    gen = all(generic3(SUP[(i, j)], SUP[(i, l)], SUP[(j, l)]) for i, j, l in itertools.combinations(range(nw), 3))
    if not gen: stats['families_not_generic'] += 1; continue
    nfam += 1
    pairs = [(i, j) for i in range(nw) for j in range(nw) if i != j]
    random.shuffle(pairs); done3 = set(); done4 = set(); c3 = c4 = 0
    for (i, j) in pairs[:40]:
        S = SUP[(i, j)]; t = agr(W[i], W[j])
        okrule = {l: all(L.is_sc(SUP[(x, l)]) or agr(W[x], W[l]) >= t for x in (i, j)) for l in range(nw) if l not in (i, j)}
        for x in range(N):
            a, b = W[i][x], W[j][x]
            for l in okrule:
                c = W[l][x]
                if c in (a, b): continue
                key = (S, a, b, c, okrule[l])
                if key not in done3:
                    done3.add(key); c3 += 1
                    im = int(L.std_images([S], [36 * a + 6 * b + c], 3)[0]); std = 'diag' if a == b else 'off'
                    for mpos in ([False, True] if okrule[l] else [False]):
                        stats['3w_%s_%s' % (std, '+m' if mpos else '-m')] += 1
                        if not sat(3, std, im, mpos): bad2.append((fn.split('/')[-1], 3, i, j, l, x, mpos)); stats['REFUTED'] += 1
            ls = [l for l in okrule if W[l][x] not in (a, b)]
            for l1, l2 in itertools.combinations(ls, 2):
                c1, c2 = W[l1][x], W[l2][x]
                if c1 == c2: continue
                r5 = okrule[l1] and okrule[l2] and (L.is_sc(SUP[(l1, l2)]) or agr(W[l1], W[l2]) >= t)
                key = (S, a, b, min(c1, c2), max(c1, c2), r5)
                if key in done4 or c4 >= 400: continue
                done4.add(key); c4 += 1
                im = int(L.std_images([S], [216 * a + 36 * b + 6 * c1 + c2], 4)[0]); std = 'diag' if a == b else 'off'
                for mpos in ([False, True] if r5 else [False]):
                    stats['4w_%s_%s' % (std, '+m' if mpos else '-m')] += 1
                    if not sat(4, std, im, mpos): bad2.append((fn.split('/')[-1], 4, i, j, l1, l2, x, mpos)); stats['REFUTED'] += 1
    famlog.append((fn.split('/')[-1], N, nw, c3, c4))
    print('a2', fn.split('/')[-1], N, nw, c3, c4, dict(stats).get('REFUTED', 0), round(time.time() - t0, 1), flush=True)
out['a2'] = dict(families_used=nfam, stats=dict(stats), refuted=bad2, families=famlog)
json.dump(out, open(HERE + '/ctrl_a.json', 'w'), indent=1, default=str)
print(json.dumps({k: (v if k != 'families' else len(v)) for k, v in out['a2'].items()}))
print('a1', out['a1']['sc_total_support_patterns'], dict(res), 'refuted', len(bad))
