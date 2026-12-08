#!/usr/bin/env python3
"""lrat_core.py NCLAUSES IN.lrat FULL.desc OUT.desc OUT.lrat

Untrusted post-processing of a `drat-trim -L` proof of the full clause set of a P' cube (written by
`ppcube emit`, one descriptor per clause in FULL.desc): keeps the original clauses that the proof uses
(the UNSAT core), writes their descriptors to OUT.desc (in file order) and the proof renumbered for that
list to OUT.lrat (originals 1..|core|, added clauses |core|+1, |core|+2, ... in order, as the LRAT
checker of Lean core needs; RAT hints renumbered too; deletions of clauses outside the core dropped).
Lean then builds the clauses of OUT.desc itself and checks OUT.lrat against them."""
import sys
n = int(sys.argv[1])
lines = []
used = set()
for line in open(sys.argv[2]):
    t = line.split()
    if not t or t[0] == 'c':
        continue
    lines.append(t)
    if t[1] == 'd':
        continue
    z = t.index('0', 1)
    for h in t[z + 1:-1]:
        h = abs(int(h))
        if h <= n:
            used.add(h)
core = sorted(used)
newid = {o: k + 1 for k, o in enumerate(core)}
ren = {}
nxt = len(core) + 1
out = open(sys.argv[5], 'w')
def R(i):
    return newid[i] if i <= n else ren[i]
for t in lines:
    if t[1] == 'd':
        ids = [R(int(x)) for x in t[2:-1] if (int(x) <= n and int(x) in newid) or int(x) in ren]
        if ids:
            out.write('%d d %s 0\n' % (nxt - 1, ' '.join(map(str, ids))))
        continue
    i = int(t[0]); z = t.index('0', 1)
    assert t[-1] == '0'
    lits = t[1:z]; hints = t[z + 1:-1]
    hs = [(R(int(h)) if int(h) > 0 else -R(-int(h))) for h in hints]
    ren[i] = nxt
    out.write(' '.join([str(nxt)] + lits + ['0'] + [str(h) for h in hs] + ['0']) + '\n')
    nxt += 1
out.close()
want = set(core)
od = open(sys.argv[4], 'w')
k = 0
for line in open(sys.argv[3]):
    k += 1
    if k in want:
        od.write(line)
od.close()
assert k == n, (k, n)
print('core', len(core), 'added', len(ren))
