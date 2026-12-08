# scan2.py (L-QD): depth-2 SUBTREE SCAN for a support (D free, no hypotheses).
#   For every diagonal cell (a,a;c) (one per orbit of Aut(S)): the instance with ONE level-1 word p covering an (a,a)-row in
#   colour c and conditional words covering a row of (u,v,p)-type (g,g,g) in colour c3, for all g with (g,g) in S,
#   g not in {a,c}, and all c3 not in {g,a,c}.   INFEASIBLE for one cell  =>  the support is killed (Theorem 3.2).
#   python3 scan2.py LIST START COUNT CAP_PER_CELL CAP_PER_SUPPORT OUT.jsonl
import sys, json, time, itertools, random, os
import dq, gen
which, start, count, cap, capS, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), sys.argv[6]
if which == 'res54': L = [dict(mask=r['mask']) for r in json.load(open('/home/user/erdos811-workspace/prover/lanes/LQH/residue_a.json'))]
else: L = json.load(open('classb_sample200.json'))
order = list(range(len(L))); random.Random(5).shuffle(order)
done = {json.loads(l)['idx'] for l in open(out)} if os.path.exists(out) else set()
def orbits(S, cells):
    seen = set(); reps = []
    for cell in cells:
        if cell in seen: continue
        reps.append(cell)
        for pi in itertools.permutations(range(6)):
            for sw in (0, 1):
                if {((pi[b], pi[a]) if sw else (pi[a], pi[b])) for a, b in S} == S: seen.add((pi[cell[0]], pi[cell[1]], pi[cell[2]]))
    return reps
for i in order[start:start + count]:
    if i in done: continue
    S = gen.Sof(L[i]['mask']); diag = [a for a in range(6) if (a, a) in S]; t0 = time.time(); res = []; kill = None
    for (a, _, c) in orbits(S, [(a, a, c) for a in diag for c in range(6) if c != a]):
        if time.time() - t0 > capS: res.append('capS'); break
        I = dq.Inst(S); n = I.add_cov(0, (a, a), c)
        for g in diag:
            if g in (a, c): continue
            for c3 in range(6):
                if c3 not in (g, a, c): I.add_cov(n, (g, g, g), c3)
        I.finalize(); r, it = I.run(tlimit=cap); res.append([a, c, r, len(I.cuts), I.unverified])
        if r == 'INFEASIBLE' and I.unverified == 0:
            kill = [a, c]; I.export('certs/%s_%d_sub_%d%d.json' % (which, i, a, c), name='%s %d subtree (%d,%d;%d)' % (which, i, a, a, c)); break
    rec = dict(idx=i, mask=L[i]['mask'], cells=len(S), kill=kill, tried=res, sec=round(time.time() - t0, 1), info={k: v for k, v in L[i].items() if k != 'mask'})
    open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:400], flush=True)
