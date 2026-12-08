#!/usr/bin/env python3
"""transfer_bf.py (L-QT): brute-force check of the words stored in transfer.jsonl (word-level SAT answer for the S4 tree on the star with centre).
 Checks, without any solver: balance; D_uv; requirements and triggers of the tree; no rainbow hexagon in any triple of words inside a node;
 every pair inside a node is sc or has at least agr(u,v) agreement rows."""
import json, itertools
J = json.load(open('/home/user/erdos811-workspace/prover/lanes/LQD/certs/starlem_51_1234_c2_hand_vcol.json'))
masks = []
for B in itertools.combinations(range(6), 3):
    if 0 in B: masks += [{(a, b) for a in range(6) for b in range(6) if (a in B) == (b in B)}, {(a, b) for a in range(6) for b in range(6) if (a in B) != (b in B)}]
for l in open('transfer.jsonl'):
    r = json.loads(l)
    if 'words' not in r: continue
    W = {int(k): [int(c) for c in v] for k, v in r['words'].items()}; N = len(W[0]); k = N // 6; u, v = W[0], W[1]
    assert all(sorted(w) == sorted(u) and all(w.count(c) == k for c in range(6)) for w in W.values()), 'balance'
    D = {}
    for x in range(N): D[(u[x], v[x])] = D.get((u[x], v[x]), 0) + 1
    t = sum(n for (a, b), n in D.items() if a == b); sup = lambda w1, w2: {(w1[x], w2[x]) for x in range(N)}
    def rf(a, b, c):
        P = [sup(a, b), sup(a, c), sup(b, c)]   # hexagon a-r1-b-r2-c-r3-a : cells (a,b),(b,c)... all six colours distinct
        for (x1, y1) in P[0]:
            for (y2, z2) in P[2]:
                for (x3, z3) in P[1]:
                    if len({x1, y1, y2, z2, x3, z3}) == 6: return False
        return True
    ok = True; active = []
    for n in J['nodes'][1:]:
        ws = [W[i] for i in n['words']]; req = n['req']; sig = req[:-1]; par = J['nodes'][n['parents'][0]]; pw = [W[i] for i in par['words']]
        rows = [x for x in range(N) if all(pw[j][x] == sig[j] for j in range(len(sig)))]; new = W[n['new'][0]]
        if n['trig'] is not None and not rows: continue
        active.append(req); assert any(new[x] == req[-1] for x in rows), ('requirement', req)
        for a, b, c in itertools.combinations(ws, 3): assert rf(a, b, c), ('rainbow hexagon', req)
        for a, b in itertools.combinations(ws, 2):
            if a is u and b is v: continue
            s = sup(a, b); agr = sum(1 for x in range(N) if a[x] == b[x]); assert agr >= t or any(s <= M for M in masks), ('min-agreement', req)
    print(json.dumps(dict(N=N, lam=k, D={'%d%d' % c: n for c, n in sorted(D.items())}, agreement_uv=t, nodes_checked=active, verdict='brute-force check passed')))
