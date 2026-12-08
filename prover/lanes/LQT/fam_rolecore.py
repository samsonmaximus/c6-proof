#!/usr/bin/env python3
"""fam_rolecore.py (L-QT, round 3): minimal contradictory sets of ROW-LEVEL coverage demands with ONE ROLE WORD PER DEMAND (no bound on words).
 Demand (class, colour, r): the role word has that colour on the r-th row of the class.  All role words are in one family with u, v.
 In-process solver (PySAT CaDiCaL 1.5.3), one assumption per demand; core, then deletion (order: SEED; seed 0 = delete from the end of
 the stage list first).  The minimal set is then re-solved by the CaDiCaL binary with ONLY its role words, with a DRAT proof (drat-trim).
 A minimal set that is UNSAT here is contradictory for every family containing u, v (any number of words): a family covering the
 demands contains one word per demand.  No row symmetry, no word symmetry.
   python3 fam_rolecore.py c n1,n2,n3,n4 VARIANT STAGES [seed] [TMO_final=900]         STAGES as in fam_ladder.py (suffix * = every row)"""
import sys, os, json, time, random, fam, fam_bf, fam_ladder
from pysat.solvers import Solver
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'fam_rolecore.jsonl')
c = int(sys.argv[1]); leaves = [int(x) for x in sys.argv[2].split(',')]; var = sys.argv[3]; stages = sys.argv[4].split(','); seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0; tmo = int(sys.argv[6]) if len(sys.argv) > 6 else 900
D = fam.star(c, leaves); reqs = []
for s in stages: reqs += fam_ladder.reqs_of(D, s)
reqs = [rq if len(rq) > 2 else None for rq in reqs]; assert all(reqs), 'row-level stages only (suffix *)'
t0 = time.time(); m = len(reqs); E = fam.Enc(D, m, var, 'req', [], rowsym=False); E.body()
if var == 'R': E.rule()
dtag = 'D' + '_'.join(''.join(map(str, r)) for r in D) if max(max(r) for r in D) < 10 else 'D' + __import__('hashlib').md5(json.dumps(D).encode()).hexdigest()[:10]
hp = fam.hexcache(E, dtag); S = Solver(name='cadical153', bootstrap_with=E.cl); u, v = E.u, E.v
for l in open(hp): S.add_clause([int(t) for t in l.split()[:-1]])
sel = []
for i, (cell, col, r) in enumerate(reqs):
    x = [y for y in range(E.N) if (u[y], v[y]) == cell][r]; sv = E.vp.id(('rsel', i)); sel.append(sv); S.add_clause([-sv, E.X(i, x, col)])
print('loaded', m, 'role words', round(time.time() - t0, 1), flush=True)
res = S.solve(assumptions=sel)
if res is not False: print('NOT UNSAT:', res); sys.exit(0)
cur = set(S.get_core()); print('first core', len(cur), 'of', m, round(time.time() - t0, 1), flush=True)
order = [s_ for s_ in reversed(sel) if s_ in cur]
if seed: random.Random(seed).shuffle(order)
for l in order:
    if l not in cur: continue
    trial = [x for x in cur if x != l]
    if S.solve(assumptions=trial) is False:
        cur = set(S.get_core()); print('  ->', len(cur), round(time.time() - t0, 1), flush=True)
S.delete(); Q = [reqs[i] for i, s_ in enumerate(sel) if s_ in cur]; print('minimal:', len(Q), Q, round(time.time() - t0, 1), flush=True)
r = fam.run(D, len(Q), var, 'req', Q, tmo=tmo, proof=True, rowsym=False)
out = dict(centre=c, leaves=leaves, N=E.N, variant=var, stages=stages, seed=seed, demands_in=m, minimal=[[list(q[0]), q[1], q[2]] for q in Q], size=len(Q), core_sec=round(time.time() - t0, 1),
           final=dict(words=len(Q), result=r['result'], header=r.get('header'), header_ok=r.get('header_ok'), cnf_md5=r.get('cnf_md5'), check=r.get('check'), solve_sec=r['solve_sec'], check_sec=r.get('check_sec'), proof_bytes=r.get('proof_bytes')))
open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
