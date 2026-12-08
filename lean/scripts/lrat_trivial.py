#!/usr/bin/env python3
"""lrat_trivial.py CNF OUT.lrat

For a CNF that is refuted by unit propagation alone ("trivial UNSAT": drat-trim then writes an empty
LRAT file), writes the one-line LRAT proof: the empty clause with the propagation sequence as hints.
Untrusted: the output is checked by the verified checker.  Exits with status 1 if unit propagation
does not reach a conflict.
"""
import sys
cls = []
for line in open(sys.argv[1]):
    t = line.split()
    if not t or t[0] in ('c', 'p'):
        continue
    cls.append([int(x) for x in t[:-1]])
val = {}
hints = []
done = False
while not done:
    progress = False
    for i, c in enumerate(cls, 1):
        if any(val.get(abs(l)) == (l > 0) for l in c):
            continue
        free = [l for l in c if abs(l) not in val]
        if not free:
            hints.append(i); done = True; break
        if len(free) == 1:
            val[abs(free[0])] = free[0] > 0
            hints.append(i); progress = True
    if not done and not progress:
        sys.exit(1)
open(sys.argv[2], 'w').write('%d 0 %s 0\n' % (len(cls) + 1, ' '.join(map(str, hints))))
