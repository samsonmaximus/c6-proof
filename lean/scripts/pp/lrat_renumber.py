#!/usr/bin/env python3
"""lrat_renumber.py NCLAUSES IN.lrat OUT.lrat

Renumbers the clause identifiers of a text LRAT proof (as written by `drat-trim -L`) so that the added
clauses are numbered NCLAUSES+1, NCLAUSES+2, ... in order.  The LRAT checker of Lean core
(Std.Tactic.BVDecide.LRAT.Internal.check) stores an added clause at the next free index and ignores the
identifier written in the proof, so it needs this numbering.  Untrusted preprocessing: the output is
checked by the verified checker.  RAT hints (negative identifiers) are renumbered as well.
"""
import sys
n = int(sys.argv[1])
ren = {}
nxt = n + 1
out = open(sys.argv[3], 'w')
def R(i):
    return i if i <= n else ren[i]
for line in open(sys.argv[2]):
    t = line.split()
    if not t or t[0] == 'c':
        continue
    if t[1] == 'd':
        ids = [R(int(x)) for x in t[2:-1] if int(x) <= n or int(x) in ren]
        if ids:
            out.write('%d d %s 0\n' % (nxt - 1, ' '.join(map(str, ids))))
        continue
    i = int(t[0]); z = t.index('0', 1)
    lits = t[1:z]; hints = t[z + 1:-1]
    assert t[-1] == '0'
    hs = [(R(int(h)) if int(h) > 0 else -R(-int(h))) for h in hints]
    ren[i] = nxt
    out.write(' '.join([str(nxt)] + lits + ['0'] + [str(h) for h in hs] + ['0']) + '\n')
    nxt += 1
out.close()
