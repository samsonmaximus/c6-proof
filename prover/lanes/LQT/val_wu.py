#!/usr/bin/env python3
"""val_wu.py (L-QT): the one-word instance must allow w = u and w = v (REF_30, point 2).
Support: 4-leaf star with centre.  For every leaf l:
  (U) w covers a row of P_l = (0,l) in colour 0 (= u's colour there) and differs from l' on EVERY row of the class P_l' = (0,l') (weight 1).
      u does this (u = 0 on P_l').  Expected: FEASIBLE.  With D fixed and free.
  (V) w covers a row of P_l in colour l (= v's colour) and differs from 0 on every row of P_l' (weight 1): v does this.  Expected: FEASIBLE.
  (X) control: w covers a row of P_l in colour 0 and differs from 0 on every row of P_l AND ... is impossible only for the covered row itself:
      target class P_l, colour g = 0, weight 1: the covered row has w = 0, so the row "w != 0 on all of P_l" is false.  Expected: INFEASIBLE."""
import json, collections, tri, s4c
from s4c import S4C
stat = collections.Counter(); q = 10
for fix in (True, False):
    hy = tri.fixD(S4C, s4c.Dof((100, 150, 200, 250), 1000), 1000) if fix else []
    for l in (1, 2, 3, 4):
        for l2 in (1, 2, 3, 4):
            if l2 == l: continue
            r, I = tri.run_one(S4C, hy, (0, l), 0, [(0, l2)], l2, q, q, 'one', 60); stat['U (only words equal to u on the target class qualify... w = u works): ' + r['result']] += 1
            if r['result'] == 'FEASIBLE': stat['U: model has D_uw diagonal on the covered class (w = u there)'] += all(k[0] == k[2] for k in r['mu1'] if k[:2] == '0%d' % l2)
            r, I = tri.run_one(S4C, hy, (0, l), l, [(0, l2)], 0, q, q, 'one', 60); stat['V (w = v works): ' + r['result']] += 1
        r, I = tri.run_one(S4C, hy, (0, l), 0, [(0, l)], 0, q, q, 'one', 60); stat['X control (impossible): ' + r['result']] += 1
print(json.dumps(dict(stat), indent=1))
