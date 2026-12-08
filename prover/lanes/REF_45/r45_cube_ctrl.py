# r45_cube_ctrl.py (REF_45, part B): controls for the 355 cubes and the cube engine's cut pool (3,383 + 3,676 cuts).
import sys, json, pickle, itertools, random, glob, time, collections
import numpy as np
from pysat.solvers import Cadical153
import r45lib as L, r45_wl as W
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
st = pickle.load(open(LQH + '/qa_state/state_af.pkl', 'rb')); cubes = st['cubes']; R = st['R']; random.seed(451); t0 = time.time(); out = {}
F = {'off': L.Std3((0, 1, 2), st['engine']['cuts_off']), 'diag': L.Std3((0, 0, 1), st['engine']['cuts_diag'])}
SV = {k: Cadical153(bootstrap_with=f.clauses()) for k, f in F.items()}
full = lambda m: [(1 + j) if (m >> j) & 1 else -(1 + j) for j in range(36)]
def ts(S):
    u = 0
    for p in L.ORD6:
        pm = sum(1 << (6 * a + p[a]) for a in range(6))
        if S & pm == pm: u |= pm
    return S != 0 and u == S
CB = [(std, lev, sum(1 << (l - 1) for l in core if l > 0), sum(1 << (-l - 1) for l in core if l < 0), core) for (std, lev, core) in cubes]
# (i), (ii): sc total-support patterns
def ts3():
    res = []
    for bits in range(1, 512):
        cells = {(i, j) for i in range(3) for j in range(3) if (bits >> (3 * i + j)) & 1}; u = set()
        for p in itertools.permutations(range(3)):
            pc = {(i, p[i]) for i in range(3)}
            if pc <= cells: u |= pc
        if u == cells: res.append(sorted(cells))
    return res
TS3 = ts3(); pats = set()
for B in itertools.combinations(range(6), 3):
    if 0 not in B: continue
    Bc = tuple(c for c in range(6) if c not in B)
    for X, Y in (((B, B), (Bc, Bc)), ((B, Bc), (Bc, B))):
        for b1 in TS3:
            m1 = sum(1 << (6 * X[0][i] + X[1][j]) for i, j in b1)
            for b2 in TS3: pats.add(m1 | sum(1 << (6 * Y[0][i] + Y[1][j]) for i, j in b2))
pats = np.array(sorted(pats), dtype=np.uint64)
nm = 0
for (std, lev, pos, neg, core) in CB: nm += int((((pats & np.uint64(pos)) == np.uint64(pos)) & ((pats & np.uint64(neg)) == 0)).sum())
refuted = 0; tested = 0
for std, bit in (('off', 1), ('diag', 0)):
    for p in pats.tolist():
        if not (p >> bit) & 1: continue
        for mlit in (109, -109):
            tested += 1
            if not SV[std].solve(assumptions=full(p) + [mlit]): refuted += 1
out['sc'] = dict(patterns=len(pats), pattern_cube_matches=nm, pool_instances=tested, pool_refuted=refuted); print('sc', out['sc'], round(time.time() - t0, 1), flush=True)
# (iii) vacuity / minimality of the cubes
nref = 0; nstd = 0; nmin = 0; sizes = collections.Counter()
for (std, lev, pos, neg, core) in CB:
    mlit = 109 if lev == 2 else -109; stdlit = 2 if std == 'off' else 1; sizes[len(core)] += 1
    if not SV[std].solve(assumptions=list(core) + [mlit]): nref += 1
    if SV[std].solve(assumptions=[l for l in core if l != stdlit] + [mlit]): nstd += 1
    if all(SV[std].solve(assumptions=[l for l in core if l != x] + [mlit]) for x in core): nmin += 1
lev2_without_rule = sum(1 for (std, lev, pos, neg, core) in CB if lev == 2 and not SV[std].solve(assumptions=list(core) + [-109]))
out['cubes'] = dict(cubes=len(CB), refuted_in_memory=nref, sat_without_standard_cell_literal=nstd, minimal=nmin, sizes=dict(sorted(sizes.items())),
                    level2_cubes_refuted_without_rule=lev2_without_rule)
print('cubes', out['cubes'], round(time.time() - t0, 1), flush=True)
# (vii) the 179 listed supports
dg = sum(1 << (7 * a) for a in range(6))
def ctype(p):
    seen = set(); o = []
    for i in range(6):
        if i in seen: continue
        n = 0; j = i
        while j not in seen: seen.add(j); j = p[j]; n += 1
        o.append(n)
    return tuple(sorted(o))
FM = [sum(1 << (6 * a + p[a]) for a in range(6)) for p in L.ORD6 if ctype(p) in ((3, 3), (6,))]
adm = sum(1 for m in R if ts(m) and not L.is_sc(m) and (m & dg) != dg and any(m & f == f for f in FM))
Rc = L.canon_arr(np.array(R, dtype=np.uint64)); match = 0
imgs = np.array([L.apply_int(m, g) for m in R for g in L.GROUP], dtype=np.uint64)
for (std, lev, pos, neg, core) in CB: match += int((((imgs & np.uint64(pos)) == np.uint64(pos)) & ((imgs & np.uint64(neg)) == 0)).sum())
rows = json.load(open(ROOT + '/prover/lanes/REF_24/af_rows.json'))
out['listed'] = dict(listed=len(R), admissible=adm, distinct_classes=len(set(Rc.tolist())), images_matching_a_cube=match,
                     same_set_as_REF_24_af_rows=(set(int(c) for c in L.canon_arr(np.array([r['mask'] for r in rows], dtype=np.uint64))) == set(Rc.tolist())))
print('listed', out['listed'], round(time.time() - t0, 1), flush=True)
# (v) word level: for every cube one random total-support support matching it literally, standard pointing
cnt = collections.Counter(); bad = []
for k, (std, lev, pos, neg, core) in enumerate(CB):
    pt = (0, 1, 2) if std == 'off' else (0, 0, 1); found = None
    for tries in range(4000):
        dens = random.choice((0.15, 0.25, 0.35))
        S = pos | sum(1 << i for i in range(36) if not (neg >> i) & 1 and random.random() < dens)
        if not ts(S) or bin(S).count('1') > 18: continue
        N0 = None
        for N in (12, 18, 24):
            if W.solve(N, S, pt[:2], False, rf=False)[0] == 'SAT': N0 = N; break
        if N0: found = (S, N0); break
    if not found: cnt['no small realisable support found'] += 1; continue
    S, N0 = found
    for N in (N0, N0 + 6):
        r = W.solve(N, S, pt, lev == 2, timeout=300)[0]; cnt['level %d %s' % (lev, r)] += 1
        if r != 'UNSAT': bad.append((k, S, N, r))
    if k % 50 == 49: print('wl', k + 1, dict(cnt), round(time.time() - t0, 1), flush=True)
out['word_level'] = dict(counts=dict(cnt), not_unsat=bad); print('word level', out['word_level'], round(time.time() - t0, 1), flush=True)
json.dump(out, open(HERE + '/cube_ctrl.json', 'w'), indent=1)
