#!/usr/bin/env python3
"""val_real.py (L-QT): validation (c).  A configuration that is REALISED by explicit words must not become infeasible when a
TRUE mixed row is added, and no cut clause (in particular none that uses a mixed row) may be false on the real words.
   python3 val_real.py words.json [ntrials] [seed]
words.json: an explicit realisation written by L-QD (`LQD/words/*.json`): S, nodes, words (checked there by wcheck.py).
For random choices of a top-level word w = the new word of a node cov(root, s, c), a target class T (a cell or a union of two
cells of S) and a colour g, the true number m = #{y in T : w(y) != g} is computed from the words and the instance
   (a) node (u,v,w) alone, D FIXED to the true matrix,   (b) the same with D free,   (c) ALL nodes of the file, D fixed (first trials only)
is run with the mixed row  q*mu_w(T, w != g) - a*D(T) >= 0,  a = floor(q*m/|T|)  (true for the real words).
Expected: FEASIBLE every time; every cut produced, evaluated on the real words, is a true clause.
Control: with a = the smallest integer making the row FALSE for this w, plus D fixed, the answer may be either (no claim)."""
import sys, json, random, collections, itertools
import numpy as np
import dq
J = json.load(open(sys.argv[1])); nt = int(sys.argv[2]) if len(sys.argv) > 2 else 20; rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
S = [tuple(s) for s in J['S']]; W = {int(k): [int(c) for c in v] for k, v in J['words'].items()}; N = len(W[0]); lam = N // 6
Dm = collections.Counter(zip(W[0], W[1])); t = sum(a == b for a, b in zip(W[0], W[1])); q = 60
top = [nd for nd in J['nodes'][1:] if nd['parents'] == [0] and len(nd['new']) == 1]
def sc(sup):
    return any(all((a in B) == (b in B) for a, b in sup) or all((a in B) != (b in B) for a, b in sup) for B in itertools.combinations(range(6), 3))
def build(nd, T, g, a, fix, full):
    hyps = [({s: lam}, Dm[s]) for s in S] if fix else []
    I = dq.Inst(S, minagr=bool(J['minagr']), hyps=hyps); n = I.add_cov(0, tuple(nd['req'][:2]), nd['req'][2]); Wm = {0: W[0], 1: W[1], I.nodes[n]['new'][0]: W[nd['new'][0]]}
    if full:
        for m in top:
            if m['id'] != nd['id']: n2 = I.add_cov(0, tuple(m['req'][:2]), m['req'][2]); Wm[I.nodes[n2]['new'][0]] = W[m['new'][0]]
    I.add_mrow(n, {(s[0], s[1], x): q for s in T for x in range(6) if x != g}, {s: a for s in T}); I.finalize(); return I, Wm
def eval_cuts(I, Wm):
    pres = {n['id']: set(zip(*[Wm[x] for x in n['words']])) for n in I.nodes}; bad = tot = withm = 0
    agr = lambda i, j: sum(a == b for a, b in zip(Wm[i], Wm[j]))
    for rec, sy in I.cuts:
        types, guards, hg = I.cut_clause(rec); tot += 1; withm += any(v for v in rec.get('theta', {}).values())
        ok = any(tuple(int(x) for x in I.T[n][ti]) in pres[n] for n, ti in types) or any(agr(i, j) < t for i, j in guards)
        bad += not ok
    return tot, withm, bad
stat = collections.Counter()
for trial in range(nt):
    nd = rnd.choice(top); w = W[nd['new'][0]]
    T = rnd.sample(S, rnd.choice((1, 1, 2))); g = rnd.randrange(6)
    rows = [y for y in range(N) if (W[0][y], W[1][y]) in T]; m = sum(1 for y in rows if w[y] != g); a = (q * m) // len(rows)
    for mode, fix, full in (('one, D fixed', True, False), ('one, D free', False, False), ('all nodes, D fixed', True, True)):
        if full and trial >= 4: continue
        I, Wm = build(nd, T, g, a, fix, full); res, it = I.run(tlimit=120); tot, withm, bad = eval_cuts(I, Wm)
        stat[mode + ': ' + res] += 1; stat[mode + ': cuts evaluated on the words'] += tot; stat[mode + ': of which use the mixed row'] += withm; stat[mode + ': cuts FALSE on the words'] += bad
        if res == 'INFEASIBLE': print('PROBLEM', nd['req'], T, g, a, mode, flush=True)
    if a < q:          # control: the smallest weight for which the row is false for THIS word (other words may still satisfy it)
        I, Wm = build(nd, T, g, a + 1, True, False); res, it = I.run(tlimit=60); stat['control (row false for the stored word), one, D fixed: ' + res] += 1
print(json.dumps(dict(file=sys.argv[1], N=N, trials=nt, **{k: v for k, v in sorted(stat.items())})))
