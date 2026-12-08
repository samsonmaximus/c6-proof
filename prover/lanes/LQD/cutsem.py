# cutsem.py (L-QD): direct test of the cut rule on REAL words.
#   python3 cutsem.py cert.json words.json
# Every cut of the certificate whose used hypotheses (eta > 0) all HOLD for these words, and every such image, is evaluated on the
# explicit words: the clause must be true (some type with g > 0 present, or a used guard false, or a used node absent).
# Uses the independent verifier's evaluation (dqverify.V.cut), not the engine.
import sys, json, itertools
import dqverify
J = json.load(open(sys.argv[1])); Wj = json.load(open(sys.argv[2])); W = {int(k): [int(c) for c in v] for k, v in Wj['words'].items()}
assert [n['words'] for n in J['nodes']] == [n['words'] for n in Wj['nodes']] and [n['req'] for n in J['nodes']] == [n['req'] for n in Wj['nodes']]
v = dqverify.V(J); t = sum(a == b for a, b in zip(W[0], W[1])); N = J['nodes']
exists = {0: True}; pres = {0: set(zip(W[0], W[1]))}
for nd in N[1:]:
    ex = all(exists[P] for P in nd['parents']) and (nd['trig'] is None or tuple(nd['trig'][1]) in pres[nd['trig'][0]])
    exists[nd['id']] = ex; pres[nd['id']] = set(zip(*[W[x] for x in nd['words']])) if ex else set()
agr = lambda p: sum(a == b for a, b in zip(W[p[0]], W[p[1]]))
def true(pos, guards, used):
    anc = set()
    for n in used: anc |= v.anc[n]
    return any(not exists[n] for n in anc) or any(tau in pres[n] for n, tau in pos) or any(agr(p) < t for p in guards)
import collections
Dm = collections.Counter(zip(W[0], W[1])); lam = len(W[0]) // 6
hold = [sum(x * Dm.get(cell, 0) for cell, x in co.items()) >= ka * lam for co, ka in v.hyps]      # which hypotheses hold for these words
tot = bad = skipped = withhyp = 0
for c in J['cuts']:
    etas = [int(h) for h, x in c['eta'] if int(x) > 0]
    pos, guards, used, hg = v.cut(c)
    if all(hold[h] for h in etas): tot += 1; withhyp += bool(etas); bad += not true(pos, guards, used)
    else: skipped += 1
    if c.get('sym'):
        for h in J.get('auts', []):
            if not all(hold[h['hm'][x]] for x in etas): skipped += 1; continue
            withhyp += bool(etas)
            p2 = [(h['nm'][n], v.timg(h, n, tau)) for n, tau in pos]; g2 = [tuple(sorted((h['wm'][p[0]], h['wm'][p[1]]))) for p in guards]
            tot += 1; bad += not true(p2, g2, [h['nm'][n] for n in used])
print(json.dumps(dict(cert=sys.argv[1], words=sys.argv[2], N=len(W[0]), nodes_existing=sum(exists.values()), clauses_evaluated=tot, of_which_using_hypotheses_that_hold=withhyp, violated=bad, skipped_because_a_used_hypothesis_fails=skipped)))
