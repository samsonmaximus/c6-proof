# rkill.py (L-QR): kill test of the scheme on REAL covering RF families.
#   Family: the split family F_B, B = {0,1,2}, N = 6k: all balanced words that take the colours of B on a fixed half R of the rows
#   and the colours of B^c on the other half, or the other way round.  It is covering and RF and all its pairs are sc, so every
#   pair (u,v) satisfies "sc or agr >= agr(u,v)" with every word: the configuration of ANY instance exists in it (Lemma 1.1).
#   For random pairs (u,v) of F_B whose support has exactly one missing diagonal colour m, and every ordered (d,c2) for which the
#   hypotheses of T(d,c2) hold for D_uv, the engine must answer FEASIBLE (never INFEASIBLE).
#   python3 rkill.py k trials tl seed [scheme=sum|diag]
import sys, json, random, time, itertools
import rtree, rsum
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/'
scheme = sys.argv[5] if len(sys.argv) > 5 else 'sum'
k, trials, tl, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed); N = 6 * k
def word(rnd, flip):
    h1 = [c for c in (0, 1, 2) for _ in range(k)]; h2 = [c for c in (3, 4, 5) for _ in range(k)]; rnd.shuffle(h1); rnd.shuffle(h2)
    return h2 + h1 if flip else h1 + h2
def near(rnd, u):
    """a word of the same orientation obtained from u by a few random transpositions inside each half (so that the diagonal is rich)."""
    v = list(u)
    for half in (range(0, N // 2), range(N // 2, N)):
        for _ in range(rnd.randrange(1, 2 * k)):
            x, y = rnd.sample(list(half), 2); v[x], v[y] = v[y], v[x]
    return v
cnt = {}; done = 0; t00 = time.time()
while done < trials and time.time() - t00 < 1000:
    u = word(rnd, 0); v = near(rnd, u); S = set(zip(u, v)); miss = [c for c in range(6) if (c, c) not in S]
    if len(miss) != 1: continue
    m = miss[0]; D = {s: sum(1 for x in range(N) if (u[x], v[x]) == s) for s in S}; done += 1
    for d, c2 in itertools.permutations([c for c in range(6) if c != m], 2):
        try: cell, c, L2, hyps = rsum.instance(S, m, d, c2, 'hand', scheme)
        except ValueError: continue
        if not all(sum(x * D[s] for s, x in co.items()) >= 0 for co, ka in hyps): continue
        rec, I = rtree.run(S, cell, c, L2, hyps, tl, 'kill_k%d_%d' % (k, done), log=None)
        cnt[rec['result']] = cnt.get(rec['result'], 0) + 1
        out = dict(k=k, scheme=scheme, trial=done, S=''.join('%d%d ' % s for s in sorted(S)), d=d, c2=c2, nhyps=len(hyps), result=rec['result'], sec=rec['sec'], cuts=rec['cuts'])
        open(SCR + 'rkill.jsonl', 'a').write(json.dumps(out) + '\n')
        if rec['result'] == 'INFEASIBLE': print('KILL TEST FAILED', json.dumps(out), ''.join(map(str, u)), ''.join(map(str, v)), flush=True)
print(json.dumps(dict(k=k, scheme=scheme, pairs=done, counts=cnt, sec=round(time.time() - t00))))
