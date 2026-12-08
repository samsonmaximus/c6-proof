#!/usr/bin/env python3
"""fam_backbone.py (L-QT, round 3): for a SATISFIABLE role instance, the set of colours each role word can take at each row over ALL models
 (possible-value map; an entry with one colour is forced = backbone).  In-process solver with assumptions; every model found marks its
 entries as possible, every UNSAT query marks one entry impossible.
   python3 fam_backbone.py 'c;n1,n2,n3,n4' VARIANT 'DEMANDS'  [maxsec] [complete]       DEMANDS: fam_pattern.py tokens, or  stages:<STAGES>;
   'complete' = only the values on the rows named by the demands are computed (exact sets for those rows)"""
import sys, os, json, time, fam, fam_pattern, fam_ladder
from pysat.solvers import Solver
HERE = os.path.dirname(os.path.abspath(__file__))
c, ls = sys.argv[1].split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]; var = sys.argv[2]; D = fam.star(c, leaves); maxsec = float(sys.argv[4]) if len(sys.argv) > 4 else 600
if sys.argv[3].startswith('stages:'):
    Q = []
    for s in sys.argv[3][7:].split(','): Q += fam_ladder.reqs_of(D, s)
else: Q = [fam_pattern.parse(t) for t in sys.argv[3].split()]
t0 = time.time(); m = len(Q); E = fam.Enc(D, m, var, 'req', Q, rowsym=False); E.body()
if var == 'R': E.rule()
dtag = 'D' + '_'.join(''.join(map(str, r)) for r in D) if max(max(r) for r in D) < 10 else 'D' + __import__('hashlib').md5(json.dumps(D).encode()).hexdigest()[:10]
S = Solver(name='cadical153', bootstrap_with=E.cl)
for l in open(fam.hexcache(E, dtag)): S.add_clause([int(t) for t in l.split()[:-1]])
N = E.N; u, v = E.u, E.v; poss = [[set() for _ in range(N)] for _ in range(m)]; imposs = [[set() for _ in range(N)] for _ in range(m)]; nmod = 0; nun = 0
def harvest():
    global nmod
    M = set(l for l in S.get_model() if l > 0); nmod += 1
    for j in range(m):
        for x in range(N): poss[j][x].add(next(cc for cc in range(6) if E.X(j, x, cc) in M))
assert S.solve(), 'instance is UNSAT'
harvest(); complete = True
only = None
if len(sys.argv) > 5 and sys.argv[5] == 'complete':      # query only the rows named by the demands (the complete rows)
    only = set()
    for (cell, col, rr) in Q: only.add([y for y in range(N) if (u[y], v[y]) == tuple(cell)][rr])
for j in range(m):
    for x in range(N):
        if only is not None and x not in only: continue
        for cc in range(6):
            if cc in poss[j][x] or cc in imposs[j][x]: continue
            if time.time() - t0 > maxsec: complete = False; break
            if S.solve(assumptions=[E.X(j, x, cc)]): harvest()
            else: imposs[j][x].add(cc); nun += 1
classes = []
for x in range(N):
    if not classes or classes[-1][0] != (u[x], v[x]): classes.append([(u[x], v[x]), []])
    classes[-1][1].append(x)
names = {(0, 0): 'C', (5, 5): 'P'}
def nm(cell): return names.get(cell) or ('A%d' % cell[0] if cell[0] == cell[1] else ('U%d' % cell[1] if cell[0] == 0 else 'V%d' % cell[0]))
print('table', c, leaves, 'N', N, 'variant', var, 'demands', sys.argv[3], '| models', nmod, 'unsat queries', nun, 'complete' if complete else 'INCOMPLETE (time cap): sets shown are lower bounds', round(time.time() - t0, 1))
out = dict(table=sys.argv[1], variant=var, demands=sys.argv[3], complete=complete, models=nmod, words=[])
for j in range(m):
    cell, col = Q[j][0], Q[j][1]; lab = '%s:%d.%d' % (nm(tuple(cell)), col, Q[j][2]); forced = sum(1 for x in range(N) if len(poss[j][x]) == 1 and complete)
    print(' role word %-8s forced rows %d of %d' % (lab, forced, N))
    if only is not None:
        print('    complete rows: ' + '  '.join('%s[%d]={%s}' % (nm((u[x], v[x])), x, ''.join(str(z) for z in sorted(poss[j][x]))) for x in sorted(only))); continue
    for cl, rows in classes: print('    %-3s %s' % (nm(cl), ' '.join('{' + ''.join(str(z) for z in sorted(poss[j][x])) + '}' for x in rows)))
    if only is None: out['words'].append(dict(role=lab, possible=[''.join(str(z) for z in sorted(poss[j][x])) for x in range(N)], forced=forced))
open(os.path.join(HERE, 'fam_backbone.jsonl'), 'a').write(json.dumps(out) + '\n')
