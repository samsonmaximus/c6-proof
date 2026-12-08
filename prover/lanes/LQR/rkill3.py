# rkill3.py (L-QR round 3): kill test of the round-3 tree families on a REAL covering RF family (split family F_B, B = {0,1,2}, N = 6k).
#   Random pairs (u,v) of F_B with at least two diagonal cells; hypotheses = H_diag of the two largest diagonal cells of D_uv (true for D_uv).
#   Trees: for every diagonal colour a and every c != a:  (a,a)->c with the conditional words on the rows of A_c ("gc"),  and with all 30
#   conditional words ("full");  and the design L1 (every first word).  The configuration of every instance exists in F_B, so the engine
#   must never answer INFEASIBLE.
#   python3 rkill3.py k pairs cap seed
import sys, json, random, time, itertools
import dq, rsum, rtree
k, pairs, cap, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed); N = 6 * k; H = N // 2
def word():
    a = [x for x in (0, 1, 2) for _ in range(k)]; b = [x for x in (3, 4, 5) for _ in range(k)]; rnd.shuffle(a); rnd.shuffle(b); return a + b
def near(u):
    v = list(u)
    for half in (range(0, H), range(H, N)):
        for _ in range(rnd.randrange(1, 2 * k)):
            x, y = rnd.sample(list(half), 2); v[x], v[y] = v[y], v[x]
    return v
def run(S, hyps, firsts):
    I = dq.Inst(S, minagr=True, hyps=hyps)
    for a, b, c, l2 in firsts:
        p = I.add_cov(0, (a, b), c)
        for sig, c3 in l2: I.add_cov(p, sig, c3)
    I.finalize(); t0 = time.time(); res, it = I.run(tlimit=cap); return res, round(time.time() - t0, 1), len(I.nodes)
done = 0; cnt = {}
while done < pairs:
    u = word(); v = near(u); S = set(zip(u, v)); diag = [c for c in range(6) if (c, c) in S]
    if len(diag) < 2: continue
    D = {s: sum(1 for x in range(N) if (u[x], v[x]) == s) for s in S}; d, c2 = sorted(diag, key=lambda c: -D[(c, c)])[:2]; done += 1
    hyps = rsum.diaghyps(S, None, [d, c2], [g for g in diag if g not in (d, c2)]); assert all(sum(x * D[s] for s, x in co.items()) >= 0 for co, ka in hyps)
    jobs = [('L1', [(a, b, c, []) for (a, b) in sorted(S) for c in range(6) if c not in (a, b)])]
    for a, c in itertools.permutations(range(6), 2):
        if (a, a) not in S: continue
        if (c, c) in S: jobs.append(('gc %d%d' % (a, c), [(a, a, c, [((c, c, c), c3) for c3 in range(6) if c3 != c])]))
        jobs.append(('full %d%d' % (a, c), [(a, a, c, [((g, g, g), c3) for g in diag for c3 in range(6) if c3 != g])]))
    for name, firsts in jobs:
        res, sec, nodes = run(S, hyps, firsts); cnt[res] = cnt.get(res, 0) + 1
        out = dict(k=k, pair=done, S=' '.join('%d%d' % s for s in sorted(S)), region=[d, c2], tree=name, nodes=nodes, result=res, sec=sec, u=''.join(map(str, u)), v=''.join(map(str, v)))
        open(rtree.SCR + 'rkill3.jsonl', 'a').write(json.dumps(out) + '\n')
        if res == 'INFEASIBLE': print('KILL TEST FAILED', json.dumps(out), flush=True)
print(json.dumps(dict(k=k, pairs=done, counts=cnt)))
