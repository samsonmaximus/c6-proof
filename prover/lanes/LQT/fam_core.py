#!/usr/bin/env python3
"""fam_core.py (L-QT, round 3): which coverage demands make "m further words, rainbow-free, covering" contradictory?
 Row-level demands (row x, colour c): SOME of the m words has colour c at row x (words shared, no roles).  With all demands this is the FULL
 question at this m.  An in-process solver (PySAT, CaDiCaL 1.5.3) with one assumption per demand gives an unsatisfiable core, which is then
 shrunk by deletion (a demand is dropped if the rest is still UNSAT).  The result Q is minimal for THIS m.  Then, with the CaDiCaL binary:
   (1) Q at m words again, with a DRAT proof (drat-trim);  (2) Q at m+1, m+2, ... shared words;  (3) Q with |Q| ROLE words (one word per demand).
 If (3) is UNSAT, Q is contradictory for every number of words (a family covering Q contains |Q| words, one per demand).
 No row symmetry is used (the demands are not symmetric); the m shared words are ordered lexicographically on the first 20 rows.
   python3 fam_core.py c n1,n2,n3,n4 m VARIANT [TMO_follow=300] [seed]"""
import sys, os, json, time, random, fam, fam_bf
from pysat.solvers import Solver
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'fam_core.jsonl')
c = int(sys.argv[1]); leaves = [int(x) for x in sys.argv[2].split(',')]; m = int(sys.argv[3]); var = sys.argv[4]; tmo = int(sys.argv[5]) if len(sys.argv) > 5 else 300; seed = int(sys.argv[6]) if len(sys.argv) > 6 else 0
D = fam.star(c, leaves); t0 = time.time(); E = fam.Enc(D, m, var, 'sel'); E.body(); E.wordsym(min(20, E.N))
if var == 'R': E.rule()
dtag = 'D' + '_'.join(''.join(map(str, r)) for r in D) if max(max(r) for r in D) < 10 else 'D' + __import__('hashlib').md5(json.dumps(D).encode()).hexdigest()[:10]
hp = fam.hexcache(E, dtag); S = Solver(name='cadical153', bootstrap_with=E.cl)
for l in open(hp): S.add_clause([int(t) for t in l.split()[:-1]])
sel = dict(E.sel); inv = {v: k for k, v in sel.items()}; u, v = E.u, E.v
def name(x, col):
    cell = (u[x], v[x]); rows = [y for y in range(E.N) if (u[y], v[y]) == cell]; return (cell, col, rows.index(x))
assert S.solve(assumptions=list(sel.values())) is False, 'full covering with m words is SAT (or undecided)'
core = [l for l in S.get_core()]; print('first core', len(core), 'of', len(sel), round(time.time() - t0, 1), flush=True)
order = list(core); random.Random(seed).shuffle(order)
# prefer to keep demands on the centre row and drop the others first: try to delete non-centre demands first
if seed == 0: order.sort(key=lambda l: (u[inv[l][0]], v[inv[l][0]]) == (0, 0))
cur = set(core)
for l in order:
    if l not in cur: continue
    trial = [x for x in cur if x != l]
    if S.solve(assumptions=trial) is False:
        cur = set(S.get_core()) if S.get_core() is not None else set(trial)
Q = sorted(name(*inv[l]) for l in cur); print('minimal for m =', m, ':', len(Q), 'demands', round(time.time() - t0, 1), flush=True); S.delete()
out = dict(centre=c, leaves=leaves, N=E.N, m=m, variant=var, seed=seed, core=[[list(q[0]), q[1], q[2]] for q in Q], size=len(Q), core_sec=round(time.time() - t0, 1), follow=[])
r = fam.run(D, m, var, 'shared', Q, tmo=max(tmo, 600), proof=True)
out['follow'].append(dict(words=m, mode='shared', result=r['result'], header=r.get('header'), header_ok=r.get('header_ok'), cnf_md5=r.get('cnf_md5'), check=r.get('check'), solve_sec=r['solve_sec'])); print(json.dumps(out['follow'][-1]), flush=True)
def bf(r, mode):
    W = [[int(ch) for ch in w] for w in r['words']]; ok = fam_bf.balanced(W) and fam_bf.table(W[0], W[1]) == D and fam_bf.check_A(W) is None and fam_bf.check_B(W) is None and (var != 'R' or not fam_bf.rule(W))
    for i, (cell, col, rr) in enumerate(Q):
        x = [y for y in range(E.N) if (u[y], v[y]) == cell][rr]; ok = ok and ((W[2 + i][x] == col) if mode == 'role' else any(w[x] == col for w in W))
    return ok
for mm in range(m + 1, min(len(Q), m + 4) + 1):
    if mm >= len(Q): break
    r = fam.run(D, mm, var, 'shared', Q, tmo=tmo, proof=True); d = dict(words=mm, mode='shared', result=r['result'], solve_sec=r['solve_sec'], check=r.get('check'), header=r.get('header'), cnf_md5=r.get('cnf_md5'))
    if 'words' in r: d['bf_ok'] = bf(r, 'shared'); d['model'] = r['words']
    out['follow'].append(d); print(json.dumps({k: x for k, x in d.items() if k != 'model'}), flush=True)
    if r['result'] != 'UNSAT': break
r = fam.run(D, len(Q), var, 'req', Q, tmo=tmo, proof=True, rowsym=False); d = dict(words=len(Q), mode='role', result=r['result'], solve_sec=r['solve_sec'], check=r.get('check'), header=r.get('header'), header_ok=r.get('header_ok'), cnf_md5=r.get('cnf_md5'))
if 'words' in r: d['bf_ok'] = bf(r, 'role'); d['model'] = r['words']
out['follow'].append(d); print(json.dumps({k: x for k, x in d.items() if k != 'model'}), flush=True)
open(LOG, 'a').write(json.dumps(out) + '\n'); print('Q =', Q)
