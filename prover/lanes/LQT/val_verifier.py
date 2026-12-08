#!/usr/bin/env python3
"""val_verifier.py (L-QT): negative controls for the verifiers (control (d), verifier side).  Everything is written to the scratch
directory; nothing in certs/ is changed.
 T0  the genuine bundle is accepted.
 T1  WRONG WEIGHTS: the engine is run on the same region with weights whose sum is > 1 (a "kill" that the rule does not justify);
     the three instances come out INFEASIBLE and are individually valid certificates, but tqbundle must REJECT the bundle.
 T2  a bundle that states smaller weights than the mixed rows of its instances actually use (the instances then prove less than the
     bundle claims... or more: any mismatch must be rejected): REJECT.
 T3  an instance certificate whose mixed-row multipliers theta are set to 0 in every cut: the cuts are no longer valid (assertion) or
     the CNF is no longer UNSAT: NOT CERTIFIED.
 T4  an instance certificate whose mixed row is made weaker in the file (coefficient a lowered) while the cuts are kept: the cuts
     that use the row must fail the integer check (g_0 > 0 or a positive type appears): REJECT or not UNSAT.
 T5  colours not a permutation / a class outside S: REJECT.
 T6  a zero weight (REF_30): REJECT.
   python3 val_verifier.py bundle.json"""
import sys, os, json, copy, shutil, traceback
import tqbundle, tqverify, tri, mkbundle
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/negctl'
os.makedirs(SCR, exist_ok=True)
src = sys.argv[1]; d0 = os.path.dirname(os.path.abspath(src)); B = json.load(open(src)); out = {}

def stage(Bn, certs=None, tag='t'):
    d = os.path.join(SCR, tag); os.makedirs(d, exist_ok=True)
    for e in Bn['instances']:
        if certs and e['cert'] in certs: json.dump(certs[e['cert']], open(os.path.join(d, e['cert']), 'w'))
        else: shutil.copy(os.path.join(d0, e['cert']), os.path.join(d, e['cert']))
    p = os.path.join(d, 'b.bundle.json'); json.dump(Bn, open(p, 'w')); return p, d

def run(p, d):
    try:
        r = tqbundle.check(p, d); return r['verdict'] + ' ' + str([(x['result'], x['check']) for x in r['instances']])
    except AssertionError as ex: return 'REJECTED (assertion: %s)' % (str(ex) or traceback.extract_tb(ex.__traceback__)[-1].line.strip()[:110])

p, d = stage(B, tag='T0'); out['T0 genuine bundle'] = run(p, d)
# T1: wrong weights.  Engine run with weights a_i + bump (sum > q) on the same region.
S = [tuple(s) for s in B['S']]; hy = [({tuple(k): v for k, v in co}, ka) for co, ka in B['hyps']]; col = B['colours']; q = B['q']
g = {1: col[0], 2: col[2], 3: col[4]}; c = {1: col[1], 2: col[3], 3: col[5]}
bad = [a + (q - sum(B['weights'])) // 3 + q // 5 for a in B['weights']]; certs = {}; res = []; Bn = copy.deepcopy(B); Bn['weights'] = bad
for e in Bn['instances']:
    i = e['i']; j = tri.TGT[i]; f = os.path.join(SCR, 'T1_' + e['cert'])
    rec, I = tri.run_one(S, hy, tuple(e['cell']), c[i], [tuple(s) for s in B['classes'][j - 1]], g[j], bad[i - 1], q, e.get('design', 'one'), 600, export=f, name='wrong weights')
    res.append(rec['result']); certs[e['cert']] = json.load(open(f)) if rec['result'] == 'INFEASIBLE' else None
out['T1 wrong weights'] = dict(weights=bad, q=q, sum_over_q=round(sum(bad) / q, 3), engine=res)
if all(r == 'INFEASIBLE' for r in res):
    single = [tqverify.verify(os.path.join(SCR, 'T1_' + e['cert']), SCR, log=False) for e in Bn['instances']]
    out['T1 wrong weights']['instances_alone (valid statements about one word each)'] = [(r['result'], r['check']) for r in single]
    p, d = stage(Bn, certs, 'T1'); out['T1 wrong weights']['tqbundle'] = run(p, d)
# T2: bundle states other weights than its instances use
Bn = copy.deepcopy(B); Bn['weights'] = [max(0, a - 1) for a in B['weights']]; p, d = stage(Bn, tag='T2'); out['T2 bundle weights differ from the rows of the instances'] = run(p, d)
# T3: theta := 0
e0 = B['instances'][0]; J = json.load(open(os.path.join(d0, e0['cert']))); J3 = copy.deepcopy(J); n3 = 0
for cu in J3['cuts']:
    if any(int(x) > 0 for _, x in cu.get('theta', [])): cu['theta'] = []; n3 += 1
p, d = stage(B, {e0['cert']: J3}, 'T3'); out['T3 theta set to 0 in %d cuts' % n3] = run(p, d)
# T4: mixed row weakened in the instance file (a lowered), cuts kept; the bundle is adjusted so that the row check passes
J4 = copy.deepcopy(J); i0 = e0['i']
for it in J4['mrows'][0]['dco']: it[1] = it[1] - 1
Bn = copy.deepcopy(B); Bn['weights'][i0 - 1] -= 1; p, d = stage(Bn, {e0['cert']: J4}, 'T4'); out['T4 row weakened in the file, cuts kept'] = run(p, d)
# T5
Bn = copy.deepcopy(B); Bn['colours'] = [col[0], col[0]] + col[2:]; p, d = stage(Bn, tag='T5a'); out['T5a colours not the six colours'] = run(p, d)
Bn = copy.deepcopy(B); miss = next((a, b) for a in range(6) for b in range(6) if (a, b) not in S); Bn['classes'][0] = [list(miss)]; p, d = stage(Bn, tag='T5b'); out['T5b class outside S'] = run(p, d)
Bn = copy.deepcopy(B); Bn['weights'][1] = 0; p, d = stage(Bn, tag='T6'); out['T6 a zero weight'] = run(p, d)
print(json.dumps(out, indent=1))
