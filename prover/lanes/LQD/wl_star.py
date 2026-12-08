# wl_star.py (L-QD): word-level cross-check of the star subtree lemma (cert instance) at N = 6k for every leaf profile.
#   python3 wl_star.py cert.json k [timeout] [hyp|all|viol]   hyp: profiles satisfying n1,n2 <= n3<=n4<=n5; viol: some profiles violating it
import sys, json, itertools, time
import wl, wcheck
J = json.load(open(sys.argv[1])); k = int(sys.argv[2]); tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 300; mode = sys.argv[4] if len(sys.argv) > 4 else 'hyp'
S = {tuple(s) for s in J['S']}; leaves = sorted(l for l in range(1, 6) if (0, l) in S); centre = (0, 0) in S
def Dof(n, m=0):
    D = [[0] * 6 for _ in range(6)]; D[0][0] = m
    for l in range(1, 6):
        x = n.get(l, 0); D[0][l] = D[l][0] = x; D[l][l] = (sum(n.values()) + m) - x
    return D
def profiles(k):
    out = []
    for m in (range(1, k) if centre else [0]):
        for n in itertools.product(range(1, k), repeat=len(leaves)):
            if sum(n) + m != k: continue
            n = dict(zip(leaves, n)); E = [n[g] for g in leaves if g not in (1, 2)]
            hyp = all(n.get(1, 0) <= x and n.get(2, 0) <= x for x in E)
            if E != sorted(E): continue
            if (mode == 'hyp' and hyp) or (mode == 'viol' and not hyp) or mode == 'all': out.append((n, m))
    return out
for n, m in profiles(k):
    res, words, info = wl.solve(J, Dof(n, m), tmo, tag='wlstar')
    rec = dict(cert=sys.argv[1].split('/')[-1], k=k, n=[n[l] for l in leaves], centre=m, result=res, **info)
    if res == 'SAT':
        chk = wcheck.check(dict(S=J['S'], minagr=J['minagr'], nodes=J['nodes'], words={str(i): w for i, w in words.items()})); rec['wcheck'] = chk
    print(json.dumps(rec), flush=True); open('/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/wl_star.jsonl', 'a').write(json.dumps(rec) + '\n')
