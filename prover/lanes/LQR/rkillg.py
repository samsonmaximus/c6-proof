# rkillg.py (L-QR): kill test of the GROWTH pipeline on real covering RF families (split family F_B, see rkill.py).
#   For random pairs (u,v) of F_B (any support with at least two diagonal cells), (d,c2) := two largest diagonal cells of D_uv; the growth
#   loop from T(d,c2) with H_diag(d,c2) must never return INFEASIBLE (FEASIBLE rounds, RESISTS or UNKNOWN are all fine).
#   python3 rkillg.py k trials cap seed
import sys, json, random, time
import rsum, rgrow, rtree
k, trials, cap, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed); N = 6 * k
def word(flip):
    h1 = [c for c in (0, 1, 2) for _ in range(k)]; h2 = [c for c in (3, 4, 5) for _ in range(k)]; rnd.shuffle(h1); rnd.shuffle(h2)
    return h2 + h1 if flip else h1 + h2
def near(u):
    v = list(u)
    for half in (range(0, N // 2), range(N // 2, N)):
        for _ in range(rnd.randrange(1, 2 * k)):
            x, y = rnd.sample(list(half), 2); v[x], v[y] = v[y], v[x]
    return v
done = 0; cnt = {}
while done < trials:
    u = word(0); v = near(u); S = set(zip(u, v)); diag = [c for c in range(6) if (c, c) in S]
    if len(diag) < 2 or len(diag) == 6: continue
    D = {s: sum(1 for x in range(N) if (u[x], v[x]) == s) for s in S}; top = sorted(diag, key=lambda c: -D[(c, c)])[:2]; d, c2 = top; done += 1
    cell, c, L2, hyps = rsum.instance(S, None, d, c2, 'hand', 'diag'); assert all(sum(x * D[s] for s, x in co.items()) >= 0 for co, ka in hyps)
    t0 = time.time(); res, rec = rgrow.grow(S, [(cell, c)], hyps, cap, 'killg', l2={0: L2}, mode='out', verbose=False)
    out = dict(k=k, trial=done, S=' '.join('%d%d' % s for s in sorted(S)), d=d, c2=c2, result=res, rounds=[(r['nodes'], r['result']) for r in rec['rounds']], sec=round(time.time() - t0, 1), u=''.join(map(str, u)), v=''.join(map(str, v)))
    open(rtree.SCR + 'rkillg.jsonl', 'a').write(json.dumps(out) + '\n'); cnt[res] = cnt.get(res, 0) + 1
    print(('KILL TEST FAILED ' if res == 'INFEASIBLE' else '') + json.dumps(out)[:330], flush=True)
print(json.dumps(dict(k=k, trials=done, counts=cnt)))
