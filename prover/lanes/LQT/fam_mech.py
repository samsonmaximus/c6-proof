#!/usr/bin/env python3
"""fam_mech.py (L-QT, round 3): statistics of stored SAT models (fam_sets.jsonl) for the mechanism question.  No solver.
 For every model: for every role word w (demand: row x of class T, colour a)
   - its values on the OTHER complete rows (the rows named by the other demands), by class;
   - the multiset of colours on each row class compared with u (how many extra / missing copies of each colour per class).
 Aggregated over role words: for role words of class T and colour a, the set of values seen on complete rows of each other class."""
import sys, json, collections, fam, fam_ladder
names = {(0, 0): 'C', (5, 5): 'P'}
def nm(cell): return names.get(cell) or ('A%d' % cell[0] if cell[0] == cell[1] else ('U%d' % cell[1] if cell[0] == 0 else 'V%d' % cell[0]))
for l in open('fam_sets.jsonl'):
    r = json.loads(l)
    if 'model' not in r or (len(sys.argv) > 1 and r['stages'] != sys.argv[1]) or (len(sys.argv) > 2 and '%d;%s' % (r['centre'], ','.join(map(str, r['leaves']))) != sys.argv[2]): continue
    D = fam.star(r['centre'], r['leaves']); u, v, k = fam.layout(D); N = len(u); Q = []
    for s in r['stages'].split(','): Q += fam_ladder.reqs_of(D, s)
    W = [[int(c) for c in w] for w in r['model']]; rows_of = collections.defaultdict(list)
    for x in range(N): rows_of[(u[x], v[x])].append(x)
    comp = collections.defaultdict(set)
    for (cell, col, rr) in Q: comp[cell].add(rows_of[cell][rr])
    seen = collections.defaultdict(collections.Counter); extra = collections.defaultdict(collections.Counter)
    for i, (cell, col, rr) in enumerate(Q):
        w = W[2 + i]; x = rows_of[cell][rr]
        for cell2, rs in comp.items():
            for y in rs:
                if y != x: seen[(nm(cell), 'own' if col not in (0, 5) else col, nm(cell2))][('own' if w[y] == col else 'u' if w[y] == u[y] else w[y])] += 1
        # where do the extra copies of each colour sit (relative to u)?
        for cl, rs in rows_of.items():
            cnt = collections.Counter(w[y] for y in rs); base = collections.Counter(u[y] for y in rs)
            for c in range(6):
                d = cnt[c] - base[c]
                if d > 0: extra[(nm(cell), col)][(c, nm(cl))] += d
    print('==', r['stages'], r['centre'], r['leaves'], 'N', N, 'complete rows:', {nm(c): len(s) for c, s in comp.items()})
    print(' values of role words on the OTHER complete rows   (role class, colour kind, class of the other row) -> {value: count}   [own = the word\'s own colour, u = u\'s colour there]')
    for key in sorted(seen, key=str): print('   ', key, dict(seen[key]))
