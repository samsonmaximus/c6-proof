#!/usr/bin/env python3
"""fam_dev.py (L-QT, round 3): how do role words restore balance?  Stored SAT models (fam_sets.jsonl), no solver.
 For every role word w: the list of deviations from u by class: class: u-colour -> w-colour (count); and its "mode" on every leaf l:
 number of rows of U_l = (0,l) with w = 0 / l / other, and of V_l = (l,0) with w = l / 0 / other.
   python3 fam_dev.py STAGES 'c;n1,n2,n3,n4' [role-class filter e.g. P]"""
import sys, json, collections, fam, fam_ladder
names = {(0, 0): 'C', (5, 5): 'P'}
def nm(cell): return names.get(cell) or ('A%d' % cell[0] if cell[0] == cell[1] else ('U%d' % cell[1] if cell[0] == 0 else 'V%d' % cell[0]))
st = sys.argv[1]; c, ls = sys.argv[2].split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]; flt = sys.argv[3] if len(sys.argv) > 3 else None
rec = None
for l in open('fam_sets.jsonl'):
    r = json.loads(l)
    if r['stages'] == st and r['centre'] == c and r['leaves'] == leaves and 'model' in r: rec = r
D = fam.star(c, leaves); u, v, k = fam.layout(D); N = len(u); Q = []
for s in st.split(','): Q += fam_ladder.reqs_of(D, s)
W = [[int(ch) for ch in w] for w in rec['model']]; rows_of = collections.defaultdict(list)
for x in range(N): rows_of[(u[x], v[x])].append(x)
comp = set(rows_of[cell][rr] for (cell, col, rr) in Q); stat = collections.Counter()
for i, (cell, col, rr) in enumerate(Q):
    w = W[2 + i]; lab = '%s:%d.%d' % (nm(cell), col, rr)
    if flt and nm(cell) != flt: continue
    dev = collections.Counter(); devc = collections.Counter()
    for y in range(N):
        cl = (u[y], v[y])
        if cl[0] == cl[1] and w[y] != u[y]: dev[(nm(cl) + ('*' if y in comp else ''), '%d>%d' % (u[y], w[y]))] += 1
    modes = []; excess = {}
    for l in range(1, 5):
        U = [w[y] for y in rows_of[(0, l)]]; V = [w[y] for y in rows_of[(l, 0)]]; nl = len(U)
        gain_l = U.count(l) + V.count(l) - nl; gain_0 = U.count(0) + V.count(0) - nl; other = sum(1 for z in U + V if z not in (0, l))
        modes.append('L%d[l%+d 0%+d oth%d]' % (l, gain_l, gain_0, other)); excess[l] = (gain_l, gain_0, other)
    cen = ''.join(str(w[y]) for y in rows_of[(0, 0)])
    print('%-8s centre=%s  agreement-row deviations (class, * = complete row): %s' % (lab, cen, ', '.join('%s %s x%d' % (a, b, n) for (a, b), n in sorted(dev.items()))))
    print('         leaf rows: ' + '  '.join(modes))
