# ordlift.py (L-QD): the star lemma WITHOUT the renaming hypothesis = prototype of the "guarded facts + images" mechanism
# that a symbolic cover needs.
#   Instance: the FULL star tree (all 20 subtrees (d,c2)) with ORDER GUARDS H(l<=m) on the leaf masses (starq2.build).
#   Cuts: the base cuts of the certified lemma instance (subtree (1,2), hypotheses n1,n2 <= n3,n4,n5), with every
#   hypothesis replaced by the corresponding guarded fact, plus all images under the automorphisms of the full tree.
#   No LP is solved here: the question is whether these clauses alone are UNSAT (then no renaming argument is needed).
#   python3 ordlift.py cert.json [centre]
import sys, json, time
import dq, starq2
def rec_from_json(I, c, hmap):
    r = dict(beta=c['beta'], gamma=c['gamma'], zeta={I.Sidx[tuple(s)]: v for s, v in c['zeta']}, eta={hmap[h]: v for h, v in c['eta']}, nodes={})
    for e in c['nodes']:
        r['nodes'][e['id']] = dict(alpha={P: {I.tidx(P, t): v for t, v in lst} for P, lst in e['alpha']}, y={w: vec for w, vec in e['y']}, z=e['z'], w={tuple(p): v for p, v in e['w']})
    return r
J = json.load(open(sys.argv[1])); centre = 'centre' in sys.argv; t0 = time.time()
I = starq2.build((1, 2, 3, 4, 5), centre)
assert [n['words'] for n in J['nodes']] == [n['words'] for n in map(lambda x: dict(words=list(x['words'])), I.nodes[:8])] and [n['req'] for n in J['nodes']] == [list(n['req']) if n['req'] else None for n in I.nodes[:8]]
gh = [({tuple(k): v for k, v in co}, ka) for co, ka in J['hyps']]; hmap = {i: I.nU + I.ghyps.index(h) for i, h in enumerate(gh)}
n0 = len(I.cl); k = 0
for c in J['cuts']:
    r = rec_from_json(I, c, hmap); cc = I.cut_clause(r); assert cc is not None; k += I.add_cut(r, cc, sym=True)
print('lifted', len(J['cuts']), 'base cuts ->', k, 'clauses; auts', len(I.auts()), 'time', round(time.time() - t0, 1), flush=True)
from pysat.solvers import Cadical153
# order axioms (valid for every real D of this support; NOT part of the certified cut rule yet):
#   transitivity of <= on each side, and D(0,l) = D(l,0) (line sums), i.e. H(row l<=m) <-> H(col l<=m).
import itertools
def Hvar(side, l, m):
    a, b = ((0, l), (0, m)) if side == 0 else ((l, 0), (m, 0)); return I.Hv[I.nU + I.ghyps.index(({b: 1, a: -1}, 0))]
nax = 0
if 'noaxioms' not in sys.argv:
    for side in (0, 1):
        for a, b, c in itertools.permutations(range(1, 6), 3): I.cl.append([-Hvar(side, a, b), -Hvar(side, b, c), Hvar(side, a, c)]); nax += 1
    for l, m in itertools.permutations(range(1, 6), 2): I.cl.append([-Hvar(0, l, m), Hvar(1, l, m)]); I.cl.append([Hvar(0, l, m), -Hvar(1, l, m)]); nax += 2
print('order axioms added', nax, flush=True)
S = Cadical153(bootstrap_with=I.cl); res = S.solve(); print('SAT' if res else 'UNSAT', round(time.time() - t0, 1), flush=True)
tag = 'ordlift5' + ('c' if centre else '')
if not res: print(I.export('certs/%s.json' % tag, name=tag + ': full star tree, order guards, lifted lemma cuts'))
else:
    # which order pattern does the model choose?
    M = set(l for l in S.get_model() if l > 0); print('true order facts', [I.ghyps[h - I.nU][0] for h, v in I.Hv.items() if v in M][:40])
