# rkill2.py (L-QR round 2): kill test of the round-2 device on a REAL covering RF family (split family F_B, B = {0,1,2}, N = 6k).
#   For random pairs (u,v) of F_B with 2..5 diagonal cells: region = the two largest diagonal cells of D_uv (hypotheses H_diag true for D_uv);
#   EVERY hand tree T(a,b) (a != b diagonal colours) under these hypotheses must NOT be INFEASIBLE (the configuration exists in the family).
#   python3 rkill2.py k pairs cap seed
import sys, json, random, time, itertools
import rsum, rtree
k, pairs, cap, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed); N = 6 * k; H = N // 2
def word():
    a = [x for x in (0, 1, 2) for _ in range(k)]; b = [x for x in (3, 4, 5) for _ in range(k)]; rnd.shuffle(a); rnd.shuffle(b); return a + b
def near(u):
    v = list(u)
    for half in (range(0, H), range(H, N)):
        for _ in range(rnd.randrange(1, 2 * k)):
            x, y = rnd.sample(list(half), 2); v[x], v[y] = v[y], v[x]
    return v
done = 0; cnt = {}
while done < pairs:
    u = word(); v = near(u); S = set(zip(u, v)); diag = [c for c in range(6) if (c, c) in S]
    if len(diag) < 2 or len(diag) == 6: continue
    D = {s: sum(1 for x in range(N) if (u[x], v[x]) == s) for s in S}; d, c2 = sorted(diag, key=lambda c: -D[(c, c)])[:2]; done += 1
    hyps = rsum.instance(S, None, d, c2, 'hand', 'diag')[3]; assert all(sum(x * D[s] for s, x in co.items()) >= 0 for co, ka in hyps)
    for a, b in itertools.permutations(diag, 2):
        rec, I = rtree.run(S, (a, a), b, rtree.l2_default(S, (a, a), b, 'hand'), hyps, cap, 'kill2', log=None)
        cnt[rec['result']] = cnt.get(rec['result'], 0) + 1
        out = dict(k=k, pair=done, S=' '.join('%d%d' % s for s in sorted(S)), region=[d, c2], tree=[a, b], result=rec['result'], sec=rec['sec'], u=''.join(map(str, u)), v=''.join(map(str, v)))
        open(rtree.SCR + 'rkill2.jsonl', 'a').write(json.dumps(out) + '\n')
        if rec['result'] == 'INFEASIBLE': print('KILL TEST FAILED', json.dumps(out), flush=True)
print(json.dumps(dict(k=k, pairs=done, counts=cnt)))
