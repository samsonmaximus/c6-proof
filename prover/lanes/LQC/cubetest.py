#!/usr/bin/env python3
"""cubetest.py (L-QC): cross-engine test of the cube rule.   python3 cubetest.py OUT.jsonl N CAP SEED TAG [TAG ...]
Take N random learnt cubes; for each, a random class (b) support that matches the cube and is NOT the support from which the
cube was learnt (free off-diagonal cells are set at random until the support is in the census); run design L1 on it with the
engine of lane L-QD (dq.py through gen.py, no shared cut pool, fixed support).  The cube says the support is refuted at depth 1,
so the L-QD engine must answer INFEASIBLE (or UNKNOWN at the cap), never FEASIBLE."""
import sys, json, random, os
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD'); import gen
import lookup, cq, symcanon
out, N, cap, seed, tags = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5:]
M, idx, sh, fo = lookup.load(); G = cq.Group(); rnd = random.Random(seed)
cubes = [dict(json.loads(l), tag=t) for t in tags for l in open('cubes_%s.jsonl' % t)]
offd = [6 * a + b for a in range(6) for b in range(6) if a != b]
n = 0
while n < N:
    c = rnd.choice(cubes); free = [s for s in offd if not (c['pos'] >> s & 1) and not (c['neg'] >> s & 1)]
    if not free: continue
    S = None
    for _ in range(200):
        T = c['pos'] | cq.DIAG | sum(1 << s for s in free if rnd.random() < 0.5)
        if T != c['mask'] and symcanon.canon(G, T) in idx: S = T; break
    if S is None: continue
    rec, I = gen.run(gen.Sof(S), 'L1', cap, tag='cubetest')
    r = dict(tag=c['tag'], cube=c['cube'], lits=c['lits'], support=S, cells=bin(S).count('1'), flipped_cells=bin(S ^ c['mask']).count('1'), dq_result=rec['result'], sec=rec['sec'], ok=rec['result'] != 'FEASIBLE')
    open(out, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), flush=True); n += 1
