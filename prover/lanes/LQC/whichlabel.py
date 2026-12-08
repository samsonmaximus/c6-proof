# whichlabel.py (L-QC): for a cube, which single labels (a,b,c) refute it on their own (clauses of one word only)?
#   python3 whichlabel.py TAG CUBE_ID [CUBE_ID ...]
import sys, json, pickle, numpy as np
from pysat.solvers import Cadical153
import cq
tag = sys.argv[1]; cubes = {c['cube']: c for c in map(json.loads, open('cubes_%s.jsonl' % tag))}
E = cq.Engine(); E.load('state_%s/pool.pkl' % tag); base = cq.base_clauses()
def wof(v): return -1 if v <= 36 else (v - 37) // 330
byw = [[] for _ in range(150)]; byw_nog = [[] for _ in range(150)]
for c in base:
    ws = {wof(abs(l)) for l in c} - {-1}; assert len(ws) == 1; byw[ws.pop()].append(c)
for k, g in E.log:
    L = [int(x) for x in E.G.img_lits(g, E.lits[k])]; ws = {wof(abs(l)) for l in L} - {-1}
    if len(ws) == 1: byw[next(iter(ws))].append(L)
for cid in map(int, sys.argv[2:]):
    c = cubes[cid]; assum = [1 + i for i in range(36) if c['pos'] >> i & 1] + [-(1 + i) for i in range(36) if c['neg'] >> i & 1]; out = []
    for m in range(150):
        s = Cadical153(bootstrap_with=byw[m])
        if not s.solve(assumptions=assum):
            # does the refutation need the rule of record?  (drop the two guard variables: assume both guards false is allowed only with sc)
            core = s.get_core(); out.append((cq.WORDS[m], len(core)))
        s.delete()
    D = cq.DIAG
    grid = '/'.join(''.join(('D' if a == b else '+' if c['pos'] >> (6 * a + b) & 1 else '-' if c['neg'] >> (6 * a + b) & 1 else '.') for b in range(6)) for a in range(6))
    print(cid, 'lits', c['lits'], grid, 'single labels that refute the cube alone:', out)
