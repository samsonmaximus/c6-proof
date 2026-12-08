#!/usr/bin/env python3
"""negctl2.py (L-QC, round 2): negative controls for the depth-2 parts of the verifier (designs RG and RGL).
  python3 negctl2.py CERT.json [MASK_REALISED_AT_DEPTH_2]
Each control corrupts a copy of a certificate that passes and reports whether cqverify.py rejects it.
  H  the existence literal of a join (-s(a,a)) is deleted from a clause the engine claims            -> clause mismatch
  I  the guard literal -G12 of a join is deleted from a clause the engine claims                      -> clause mismatch
  J  a join multiplier a1 is changed (+1 on the requirement type's first projection)                 -> clause mismatch
  K  a1 and a2 of a join are exchanged (marginals attached to the wrong words)                        -> clause mismatch
  L  a negative w (agreement multiplier of a join)                                                    -> sign condition
  M  the design flag is removed from the certificate                                                  -> refused
  N  (RGL only) the trigger literal -A_p(g,g,g) of a conditional node is deleted from an engine clause -> clause mismatch
  O  (RGL only) a conditional node is renamed to a different key (same multipliers)                   -> clause mismatch
  P  end to end (design RG only, needs MASK): the cube is replaced by a support for which explicit words satisfying everything
     design RG uses exist (realise_rg.py): the CNF must NOT be unsatisfiable, so nothing is certified
"""
import sys, json, copy, subprocess, os
import cqverify as V
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/'
J = json.load(open(sys.argv[1])); design = J.get('design'); assert design in ('RG', 'RGL', 'S', 'SP'); out = []
if design != 'RG': V.set_keys(design)
CB = V.NVARS2 + 1; DB = CB + 330 * len(V.CLIST)

def rejected(K):
    try: V.build(K); return False, ''
    except (AssertionError, KeyError, ValueError) as e: return True, (str(e) or type(e).__name__)[:90]

def sub(J, idx):
    """a small certificate with the clauses idx only (the controls do not need the others)."""
    K = dict(J); K['clauses'] = [J['clauses'][i] for i in idx]; K['expect'] = [list(J['expect'][i]) for i in idx]; return K

def is_join_var(v): return (V.NVARS < v < CB) or v >= DB
def joff(v): return (v - V.NVARS - 1) % 1353 if v < CB else (v - DB) % 1353
withj = [i for i, (k, pi, sw) in enumerate(J['clauses']) if J['cuts'][k].get('joins')]
assert withj, 'no cut with a join in this certificate'
assert not rejected(sub(J, withj[:200]))[0], 'the unmodified certificate must pass'

# H: existence literal of a join
for i in withj:
    k, pi, sw = J['clauses'][i]; c = V.image(J['cuts'][k], pi, sw); e = c['joins'][0]
    if e['j'][0] == 'c': continue
    a = e['j'][0]; lit = -V.v_s(a, a)
    if lit in J['expect'][i]:
        K = sub(J, [i]); K['expect'][0].remove(lit); r = rejected(K); out.append(dict(control='H: -s(a,a) of a join deleted from the engine clause', clause=i, literal=lit, rejected=r[0], reason=r[1])); break
# I: guard -G12
for i in withj:
    g = [l for l in J['expect'][i] if l < 0 and is_join_var(-l) and joff(-l) == 36]
    if g:
        K = sub(J, [i]); K['expect'][0].remove(g[0]); r = rejected(K); out.append(dict(control='I: -G12 guard deleted from the engine clause', clause=i, literal=g[0], rejected=r[0], reason=r[1])); break
else: out.append(dict(control='I: -G12 guard', result='no cut with w > 0 in this certificate', rejected=None))
# J, K, L on the first join cut
i = withj[0]; k = J['clauses'][i][0]
K = sub(J, [i]); K['cuts'] = copy.deepcopy(J['cuts']); e = K['cuts'][k]['joins'][0]
t = max(range(216), key=lambda t: e['a1'][t]); e['a1'][t] += 1 + abs(e['a1'][t]) + sum(abs(x) for x in e['a2'])
r = rejected(K); out.append(dict(control='J: a1 of a join raised on one type', cut=k, rejected=r[0], reason=r[1]))
for i2 in withj:
    k2 = J['clauses'][i2][0]; e0 = J['cuts'][k2]['joins'][0]
    if e0['a1'] != e0['a2']:
        K = sub(J, [i2]); K['cuts'] = copy.deepcopy(J['cuts']); e = K['cuts'][k2]['joins'][0]; e['a1'], e['a2'] = e['a2'], e['a1']
        r = rejected(K); out.append(dict(control='K: a1 and a2 of a join exchanged', cut=k2, rejected=r[0], reason=r[1])); break
K = sub(J, [i]); K['cuts'] = copy.deepcopy(J['cuts']); K['cuts'][k]['joins'][0]['w'] = -1; K.pop('expect')
r = rejected(K); out.append(dict(control='L: negative w of a join', cut=k, rejected=r[0], reason=r[1]))
# M: design flag removed -> main() must refuse (run the real program on a small certificate)
K = sub(J, withj[:3]); K.pop('design'); K['cubes'] = J['cubes'][:1]; p = SC + 'negctl2_M.json'; json.dump(K, open(p, 'w'))
r = subprocess.run([sys.executable, 'cqverify.py', p, SC, '--nodrat'], capture_output=True, text=True); os.remove(p)
ok = r.returncode != 0 and 'AssertionError' in r.stderr; out.append(dict(control='M: design flag removed', rejected=ok, reason=r.stderr.strip().split('\n')[-1][:90]))
if design != 'RG':
    cond = [i for i, (k, pi, sw) in enumerate(J['clauses']) if any(e['m'][0] == 'c' for e in J['cuts'][k]['nodes']) or any(e['j'][0] == 'c' for e in J['cuts'][k].get('joins', []))]
    if not cond: out.append(dict(control='N, O: conditional nodes', result='no cut with a conditional node in this certificate', rejected=None))
    else:
        i = cond[0]; k, pi, sw = J['clauses'][i]; c = V.image(J['cuts'][k], pi, sw)
        key = next(tuple(e['m']) for e in c['nodes'] if e['m'][0] == 'c') if any(e['m'][0] == 'c' for e in c['nodes']) else next(tuple(e['j']) for e in c['joins'] if e['j'][0] == 'c')
        lit = V.label_info(key)[1][1]; assert lit in J['expect'][i]
        K = sub(J, [i]); K['expect'][0].remove(lit); r = rejected(K); out.append(dict(control='N: trigger literal -A_p(g,g,g) deleted from the engine clause', clause=i, literal=lit, rejected=r[0], reason=r[1]))
        K = sub(J, [i]); K['cuts'] = copy.deepcopy(J['cuts']); done = False
        for e in K['cuts'][k]['nodes'] + K['cuts'][k].get('joins', []):
            nm = e.get('m') if 'm' in e else e.get('j')
            if nm[0] == 'c':
                _, a, c_, g, c3 = nm; c4 = next(x for x in range(6) if x not in (a, c_, g, c3)); new = ['c', a, c_, g, c4]
                if 'm' in e: e['m'] = new
                else: e['j'] = new
                done = True
        r = rejected(K); out.append(dict(control='O: conditional nodes of a cut renamed to another key (c3 changed)', cut=k, rejected=r[0], reason=r[1]))
if len(sys.argv) > 2 and design == 'RG':
    feas = int(sys.argv[2]); K = copy.deepcopy(J); K['cubes'] = [dict(pos=[i for i in range(36) if feas >> i & 1], neg=[i for i in range(36) if not feas >> i & 1])]; p = SC + 'negctl2_P.json'; json.dump(K, open(p, 'w'))
    r = subprocess.run([sys.executable, 'cqverify.py', p, SC, '--nodrat'], capture_output=True, text=True); rec = json.loads(r.stdout.strip().split('\n')[-1]); os.remove(p)
    out.append(dict(control='P: cube = a support realised by explicit words at depth 2, design RG (mask %d)' % feas, cadical=rec['result'], rejected=rec['result'] != 's UNSATISFIABLE'))
for o in out: print(json.dumps(o))
open('results_negctl.jsonl', 'a').write(json.dumps(dict(cert=os.path.basename(sys.argv[1]), design=design, controls=out)) + '\n')
print('ALL CONTROLS CAUGHT' if all(o.get('rejected') for o in out) else 'SOME CONTROL NOT CAUGHT OR NOT APPLICABLE')
