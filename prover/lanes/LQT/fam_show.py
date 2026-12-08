#!/usr/bin/env python3
"""fam_show.py: print a stored SAT model of fam_sets.jsonl by row classes.   python3 fam_show.py STAGES 'c;n1,n2,n3,n4'"""
import sys, json, fam, fam_ladder
st = sys.argv[1]; c, ls = sys.argv[2].split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]
rec = None
for l in open('fam_sets.jsonl'):
    r = json.loads(l)
    if r['stages'] == st and r['centre'] == c and r['leaves'] == leaves and 'model' in r: rec = r
W = rec['model']; D = fam.star(c, leaves); u, v, k = fam.layout(D); N = len(u); Q = []
for s in st.split(','): Q += fam_ladder.reqs_of(D, s)
classes = []
for x in range(N):
    if not classes or classes[-1][0] != (u[x], v[x]): classes.append([(u[x], v[x]), []])
    classes[-1][1].append(x)
names = {(0, 0): 'C', (5, 5): 'P'}
def nm(cell): return names.get(cell) or ('A%d' % cell[0] if cell[0] == cell[1] else ('U%d' % cell[1] if cell[0] == 0 else 'V%d' % cell[0]))
print('      ' + ' '.join('%-*s' % (len(rows), nm(cell)) for cell, rows in classes))
for i, w in enumerate(W):
    lab = 'u' if i == 0 else 'v' if i == 1 else '%s%d.%d' % (nm(tuple(Q[i - 2][0])), Q[i - 2][1], Q[i - 2][2])
    agu = sum(1 for x in range(N) if w[x] == W[0][x]); agv = sum(1 for x in range(N) if w[x] == W[1][x])
    print('%-6s' % lab + ' '.join(''.join(w[x] for x in rows) for cell, rows in classes) + '   =u:%d =v:%d' % (agu, agv))
