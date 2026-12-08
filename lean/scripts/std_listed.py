#!/usr/bin/env python3
"""std_listed.py (lane L-LEAN-STD): the 179 listed supports of the forcing part (lean_qa's listedA,
= Erdos811/QA/FData.lean listedN) in standard position.  For each listed mask m the row of record
(a, b; c1, c2) of prover/lanes/REF_24/af_rows.json (the S2 row, paper §7.1) is moved to the standard
row (0,1;2,3) or (0,0;1,2) by a group element g = (p, swap) of r45lib's convention (cell (x,y) goes
to (p[x],p[y]), or (p[y],p[x]) with swap; = Census.act (permOfList p, swap)); the image I = g·m of
smallest mask is kept.  I is tested against Lean's four-word clause set without the rule of record
(level S2) and, if not refuted there, with the rule.  Output .lake/std/listed_cubes.txt:
`table pos neg m p0..p5 swap` with pos = I and neg = its complement.  Untrusted: Lean checks
g·m = I (native_decide) and the batches."""
import os, sys, json, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import std_cubes as SC
from pysat.solvers import Solver
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.path.dirname(L)
COL = range(6)
import itertools
ORD6 = list(itertools.permutations(COL))
def cellmap(p, swap):
    g = [0] * 36
    for x in COL:
        for y in COL: g[6 * x + y] = (6 * p[y] + p[x]) if swap else (6 * p[x] + p[y])
    return g
def apply(m, g):
    o = 0
    for i in range(36):
        if (m >> i) & 1: o |= 1 << g[i]
    return o
fd = open(os.path.join(L, 'Erdos811', 'QA', 'FData.lean')).read()
listed = list(map(int, re.search(r'def listedN : List Nat := \[([^\]]*)\]', fd).group(1).split(', ')))
assert len(listed) == 179
rows = {r['mask']: r['row'] for r in json.load(open(os.path.join(REPO, 'prover', 'lanes', 'REF_24', 'af_rows.json')))}
solvers = {}
def solver(table):
    if table not in solvers:
        kind = {'S2diag': '4:0,0,1,2', 'S2off': '4:0,1,2,3'}[table]
        pool = {'S2diag': 'pool4_diag.txt', 'S2off': 'pool4_off.txt'}[table]
        res = {}
        for rule in (0, 1):
            cls, qv = SC.base_cnf(kind, rule, pool, os.path.join(L, '.lake', 'std', 'listed_base.cnf'))
            res[rule] = (Solver(name='cadical153', bootstrap_with=cls), qv)
        solvers[table] = res
    return solvers[table]
out = []; stats = {}
for m in listed:
    a, b, c1, c2 = rows[m]
    assert (m >> (6 * a + b)) & 1
    best = None
    for p in ORD6:
        for sw in (False, True):
            x, y = (p[b], p[a]) if sw else (p[a], p[b])
            if a != b:
                ok = (x, y) == (0, 1) and {p[c1], p[c2]} == {2, 3}
            else:
                ok = x == 0 and {p[c1], p[c2]} == {1, 2}
            if not ok: continue
            im = apply(m, cellmap(p, sw))
            if best is None or im < best[0]: best = (im, p, sw)
    im, p, sw = best
    table = 'S2off' if a != b else 'S2diag'
    sv = solver(table); verdict = None
    for rule in (0, 1):
        s, qv = sv[rule]
        if not s.solve(assumptions=[qv[j] if (im >> j) & 1 else -qv[j] for j in range(36)]):
            verdict = rule; break
    stats[(table, verdict)] = stats.get((table, verdict), 0) + 1
    if verdict == 1: table = {'S2off': 'M2offL', 'S2diag': 'M2diagL'}[table]
    if verdict is None: table = 'NONE'
    out.append('%s %d %d %d %s %d' % (table, im, ((1 << 36) - 1) ^ im, m, ' '.join(map(str, p)), int(sw)))
open(os.path.join(L, '.lake', 'std', 'listed_cubes.txt'), 'w').write('\n'.join(out) + '\n')
print(stats)
# the data of Erdos811/Std/ClassA.lean `listedData`: m p0..p5 sw img
with open(os.path.join(L, 'data', 'std', 'listed_gam.txt'), 'w') as f:
    for l in out:
        t = l.split()
        f.write(' '.join([t[3]] + t[4:11] + [t[1]]) + '\n')
