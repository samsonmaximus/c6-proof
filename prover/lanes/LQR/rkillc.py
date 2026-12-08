# rkillc.py (L-QR): CUT-LEVEL kill test of grown instances on a REAL covering RF family (split family F_B, B = {0,1,2}, N = 6k).
#   A pair (u,v) of F_B, (d,c2) = its two largest diagonal cells, the tree T(d,c2) with H_diag, grown for ROUNDS rounds exactly as rgrow.py does.
#   Every word of the instance is REALISED by a word of F_B chosen as in Lemma 1.1 (p covers a (d,d)-row in colour c2; for a conditional node
#   (sigma, c3): if a row of type sigma exists, a family word covering one such row in colour c3; otherwise the node does not exist).
#   Then EVERY cut the engine produced (within the cap) is evaluated on the true configuration: the clause must be true
#   (a type with g > 0 present in an existing node, or a guard with agr < t, or a missing trigger).  A false clause would be a soundness bug.
#   python3 rkillc.py k trials cap rounds seed
import sys, json, random, time, itertools
import numpy as np
import dq, rsum, rtree
k, trials, cap, rounds, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); rnd = random.Random(seed); N = 6 * k; H = N // 2
def famword(z=None, c=None):
    flip = rnd.random() < 0.5 if z is None else ((c in (0, 1, 2)) != (z < H))
    a = [x for x in (0, 1, 2) for _ in range(k)]; b = [x for x in (3, 4, 5) for _ in range(k)]; rnd.shuffle(a); rnd.shuffle(b)
    w = b + a if flip else a + b
    if z is not None:
        lo, hi = (0, H) if z < H else (H, N); j = next(y for y in range(lo, hi) if w[y] == c); w[j], w[z] = w[z], w[j]
    return w
def near(u):
    v = list(u)
    for half in (range(0, H), range(H, N)):
        for _ in range(rnd.randrange(1, 2 * k)):
            x, y = rnd.sample(list(half), 2); v[x], v[y] = v[y], v[x]
    return v
agr = lambda p, q: sum(a == b for a, b in zip(p, q))
tot = dict(pairs=0, cuts=0, false=0, results=[])
while tot['pairs'] < trials:
    u = famword(); v = near(u); S = set(zip(u, v)); diag = [c for c in range(6) if (c, c) in S]
    if len(diag) < 2 or len(diag) == 6: continue
    D = {s: sum(1 for x in range(N) if (u[x], v[x]) == s) for s in S}; d, c2 = sorted(diag, key=lambda c: -D[(c, c)])[:2]; tot['pairs'] += 1; t = agr(u, v)
    cell, c, L2, hyps = rsum.instance(S, None, d, c2, 'hand', 'diag'); l2 = list(L2)
    z0 = rnd.choice([x for x in range(N) if u[x] == d and v[x] == d]); p = famword(z0, c2)
    for rd in range(rounds + 1):
        I = dq.Inst(S, minagr=True, hyps=hyps); n1 = I.add_cov(0, cell, c); W = {0: u, 1: v, 2: p}; exists = {0: True, n1: True}
        for sig, c3 in l2:
            n = I.add_cov(n1, sig, c3); w = I.nodes[n]['new'][0]; rows = [x for x in range(N) if (u[x], v[x], p[x]) == sig]
            exists[n] = bool(rows)
            if rows: W[w] = famword(rnd.choice(rows), c3)
        I.finalize(); res, it = I.run(tlimit=cap)
        pres = {n['id']: (set(zip(*[W[x] for x in n['words']])) if exists[n['id']] else set()) for n in I.nodes}
        nfalse = 0; nctl = 0
        # negative control: the same cuts evaluated on a WRONG configuration (p replaced by a random balanced word outside the family)
        pb = [x for x in range(6) for _ in range(k)]; rnd.shuffle(pb); Wb = dict(W); Wb[2] = pb
        presb = {n['id']: (set(zip(*[Wb[x] for x in n['words']])) if exists[n['id']] else set()) for n in I.nodes}
        for rec, sy in I.cuts:
            types, guards, hg = I.cut_clause(rec)
            okb = any(tuple(int(x) for x in I.T[n][ti]) in presb[n] for n, ti in types) or any((i not in Wb or j not in Wb or agr(Wb[i], Wb[j]) < t) for i, j in guards) or any(not exists[n] for n in I.closure(list(rec['nodes'])))
            nctl += (not okb)
        tot['control_false'] = tot.get('control_false', 0) + nctl
        for rec, sy in I.cuts:
            types, guards, hg = I.cut_clause(rec); ok = any(tuple(int(x) for x in I.T[n][ti]) in pres[n] for n, ti in types)
            ok = ok or any((i not in W or j not in W or agr(W[i], W[j]) < t) for i, j in guards)
            ok = ok or any(not exists[n] for n in I.closure(list(rec['nodes'])))
            nfalse += (not ok)
        tot['cuts'] += len(I.cuts); tot['false'] += nfalse; tot['results'].append((len(I.nodes), res, len(I.cuts), nfalse))
        print(json.dumps(dict(pair=tot['pairs'], round=rd, nodes=len(I.nodes), existing=sum(exists.values()), result=res, cuts=len(I.cuts), false_cuts=nfalse, control_false_cuts=nctl)), flush=True)
        if res == 'INFEASIBLE': print('KILL TEST FAILED', ''.join(map(str, u)), ''.join(map(str, v))); break
        if res != 'FEASIBLE' or rd == rounds: break
        sol = I.model['sol']; have = set(l2)
        for vv, sig in sorted(((val, tuple(int(x) for x in I.T[n1][ti])) for ti, val in sol.get(n1, {}).items()), reverse=True):
            for c3 in range(6):
                if c3 not in sig and (sig, c3) not in have: l2.append((sig, c3)); have.add((sig, c3))
out = dict(k=k, pairs=tot['pairs'], cuts_evaluated=tot['cuts'], false_cuts=tot['false'], control_false_cuts=tot.get('control_false', 0), runs=tot['results'])
open(rtree.SCR + 'rkillc.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out))
