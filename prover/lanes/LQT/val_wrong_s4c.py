#!/usr/bin/env python3
"""val_wrong_s4c.py (L-QT): negative control (d), a "kill" obtained only with wrong weights.
 Region: 4-leaf star with centre, n_1<=n_2<=n_3<=n_4, 40% <= n/lam <= 45%; triangle of s4c_cover.py; design 'one'.
 1. minimal infeasible weights per link (bisection, D free in the region): their sum is > 1, so NO valid weight vector kills the region
    with this triangle and design;
 2. with exactly these weights (sum > 1) the three instances are INFEASIBLE and each is a verified certificate about one word;
 3. tqbundle.py must reject the bundle;
 4. semantic check on real covering RF families (val_sem): with this weight vector the conclusion of the rule is false for some
    classes and colours, i.e. a rule with these weights is unsound."""
import os, sys, json, collections, random
import s4c_cover, mkbundle, tqbundle, tqverify, tri, val_sem
from s4c import S4C
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/negctl/s4c'; os.makedirs(SCR, exist_ok=True)
lo, hi, q = 40, 45, 100; out = {}
w = s4c_cover.weights('one', lo, hi, q, 120); a = [w['links'][str(i)]['kill'] if str(i) in w['links'] else w['links'][i]['kill'] for i in (1, 2, 3)]
out['1 minimal infeasible weights'] = dict(a=a, q=q, sum=sum(a) / q)
col = s4c_cover.COL; cls = s4c_cover.CLS; g = {1: col[0], 2: col[2], 3: col[4]}; c = {1: col[1], 2: col[3], 3: col[5]}; hy = s4c_cover.region(lo, hi); insts = []; res = []
for i in (1, 2, 3):
    j = tri.TGT[i]; f = os.path.join(SCR, 'wrong_i%d.json' % i)
    rec, I = tri.run_one(S4C, hy, cls[i - 1][0], c[i], cls[j - 1], g[j], a[i - 1], q, 'one', 300, export=f, name='wrong weights S4c')
    v = tqverify.verify(f, SCR, log=False) if rec['result'] == 'INFEASIBLE' else {}
    res.append((rec['result'], v.get('result'), v.get('check'))); insts.append(dict(i=i, cell=list(cls[i - 1][0]), cert='wrong_i%d.json' % i))
out['2 instances with these weights (engine, CaDiCaL, drat-trim)'] = res
B = dict(name='wrong weights', kind='triangle', S=[list(s) for s in sorted(S4C)], hyps=[[[[list(k), v] for k, v in co.items()], ka] for co, ka in hy], classes=[[list(s) for s in T] for T in cls], colours=list(col), weights=a, q=q, instances=insts)
p = os.path.join(SCR, 'wrong.bundle.json'); json.dump(B, open(p, 'w'))
try: out['3 tqbundle'] = tqbundle.check(p, SCR)['verdict']
except AssertionError as ex: out['3 tqbundle'] = 'REJECTED: ' + str(ex)
rnd = random.Random(7); stat = collections.Counter(); al = tuple(x / q for x in a)
for rep in range(6):
    F = val_sem.Fam(val_sem.split_family(18, rnd, 80)); u, v = rnd.sample(range(F.m), 2); val_sem.test(F, val_sem.classes(F, rnd, u, v, 6), [], [al], stat, 'split N=18:')
out['4 real covering RF families, weights %s' % (al,)] = dict(stat)
print(json.dumps(out, indent=1))
