#!/usr/bin/env python3
"""negctl.py (L-QC): negative controls for the verifier (rule of evidence (iii)).   python3 negctl.py CERT.json FEASIBLE_MASK
Each control corrupts a copy of a certificate that passes, and reports whether cqverify.py rejects it.
  A  guard removed from an engine clause: a literal -s(cell) is deleted from the clause the engine claims  -> must be rejected
     (the verifier re-derives the clause from the integers and compares)
  B  the same for a positive literal +s(cell) (a cut reused outside the supports for which g_0 <= 0)        -> must be rejected
  C  the same for a guard literal -G                                                                        -> must be rejected
  D  zeta set to zero in a cut whose only strict term is zeta (Z = 0 and c_lambda = 0)                     -> side condition fails
  E  a negative zeta / a negative omega                                                                    -> sign condition fails
  F  a multiplier changed (alpha + 1 on one cell of S): the derived clause changes                          -> rejected (clause mismatch)
  G  end to end: the certificate is given a cube that fixes all 36 cells to a support that is FEASIBLE at depth 1 (explicit words
     exist): the CNF must NOT be unsatisfiable, so nothing is certified
"""
import sys, json, copy, subprocess, os
import cqverify as V
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/'
J = json.load(open(sys.argv[1])); feas = int(sys.argv[2]); out = []
def rejected(K):
    try: V.build(K); return False, ''
    except AssertionError as e: return True, str(e)[:90]
assert not rejected(J)[0], 'the unmodified certificate must pass'
def find(pred):
    for i, cl in enumerate(J['expect']):
        if i < 6300: continue                     # skip the trivial cuts
        for l in cl:
            if pred(l, cl, i): return i, l
    return None
def is_s(l): return abs(l) <= 36
def is_G(l): return abs(l) > 36 and (abs(l) - 37) % 330 in (72, 73)
for name, pred in (('A: -s(cell) guard removed', lambda l, cl, i: is_s(l) and l < 0), ('B: +s(cell) literal removed', lambda l, cl, i: is_s(l) and l > 0), ('C: -G guard removed', lambda l, cl, i: is_G(l) and l < 0)):
    f = find(pred)
    if f is None: out.append(dict(control=name, result='no such literal in this certificate')); continue
    K = copy.deepcopy(J); K['expect'][f[0]].remove(f[1]); r = rejected(K); out.append(dict(control=name, clause=f[0], literal=f[1], rejected=r[0], reason=r[1]))
# D: a cut with c_lambda = 0 whose Z comes from zeta only
for i, (k, pi, sw) in enumerate(J['clauses']):
    c = J['cuts'][k]
    if i >= 6300 and c['zeta'] and all(e['z'] == 0 for e in c['nodes']) and sum(c['beta']) + sum(c['gamma']) + sum(sum(e['y']) for e in c['nodes']) == 0:
        K = copy.deepcopy(J); K['cuts'][k]['zeta'] = []; K.pop('expect'); r = rejected(K); out.append(dict(control='D: zeta deleted, Z = 0 and c_lambda = 0', cut=k, rejected=r[0], reason=r[1])); break
else:
    k = J['clauses'][0][0]; K = copy.deepcopy(J); K['cuts'][k]['zeta'] = []; K.pop('expect'); r = rejected(K); out.append(dict(control='D: zeta deleted in a trivial cut (Z = 0, c_lambda = 0)', cut=k, rejected=r[0], reason=r[1]))
k = J['clauses'][-1][0]
K = copy.deepcopy(J); K['cuts'][k]['zeta'] = K['cuts'][k]['zeta'] + [[35, -1]] if all(s != 35 for s, v in K['cuts'][k]['zeta']) else [[s, -abs(v) - 1] for s, v in K['cuts'][k]['zeta']]; K.pop('expect'); r = rejected(K); out.append(dict(control='E1: negative zeta', cut=k, rejected=r[0], reason=r[1]))
K = copy.deepcopy(J); K['cuts'][k]['nodes'][0]['wu'] = -1; K.pop('expect'); r = rejected(K); out.append(dict(control='E2: negative omega', cut=k, rejected=r[0], reason=r[1]))
K = copy.deepcopy(J); e = K['cuts'][k]['nodes'][0]; s = 6 * e['m'][0] + e['m'][1]; e['alpha'][s] += 1; r = rejected(K); out.append(dict(control='F: alpha + 1 on the base cell of one node', cut=k, rejected=r[0], reason=r[1]))
# G: end to end
K = copy.deepcopy(J); K['cubes'] = [dict(pos=[i for i in range(36) if feas >> i & 1], neg=[i for i in range(36) if not feas >> i & 1])]; p = SC + 'negctl_G.json'; json.dump(K, open(p, 'w'))
r = subprocess.run([sys.executable, 'cqverify.py', p, SC], capture_output=True, text=True); rec = json.loads(r.stdout.strip().split('\n')[-1]); os.remove(p)
out.append(dict(control='G: cube = a support that is FEASIBLE at depth 1 (mask %d)' % feas, cadical=rec['result'], certified=rec['certified'], rejected=not rec['certified']))
for o in out: print(json.dumps(o))
open('results_negctl.jsonl', 'a').write(json.dumps(dict(cert=os.path.basename(sys.argv[1]), controls=out)) + '\n')
print('ALL CONTROLS CAUGHT' if all(o.get('rejected') for o in out) else 'SOME CONTROL NOT CAUGHT OR NOT APPLICABLE')
