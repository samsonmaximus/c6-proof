#!/usr/bin/env python3
"""val_s8words.py (L-QT, round 2): negative control with L-QD's explicit words for support 8 (N = 36; they realise the depth-1 design L1 at
D0: D(0,1) = D(1,0) = 4, D(1,2) = D(2,1) = 1, D(0,3) = D(3,0) = 1, lam = 6).
 1. D0 is located in the regions of the support-8 certificates.
 2. Depth-1 part of each certificate: every cut (and every automorphism image) whose used nodes are only the root and node 1 (the word p)
    and whose used hypotheses hold at D0 is evaluated on the stored words (u, v, p): the clause must be true.  (The certificates are of
    depth 2; cuts that involve conditional words cannot be evaluated because the file has no such words.)
 3. The depth-1 instance alone (root + p, same hypotheses, D fixed to D0) must be FEASIBLE for the engine.
   python3 val_s8words.py cert.json [cert.json ...]"""
import sys, json, collections, gzip
import tqverify, dq
W8 = json.load(open('/home/user/erdos811-workspace/prover/lanes/LQD/words/classb_8_L1_N36.json'))
W = {int(k): [int(c) for c in v] for k, v in W8['words'].items()}; N = len(W[0]); lam = N // 6; D0 = collections.Counter(zip(W[0], W[1])); t = sum(a == b for a, b in zip(W[0], W[1]))
byreq = {tuple(nd['req']): nd['new'][0] for nd in W8['nodes'][1:] if nd['parents'] == [0]}
for f in sys.argv[1:]:
    J = json.loads(gzip.open(f, 'rb').read() if f.endswith('.gz') else open(f, 'rb').read()); v = tqverify.V(J); req = tuple(J['nodes'][1]['req']); p = W[byreq[req]]
    hold = [sum(x * D0.get(cell, 0) for cell, x in co.items()) >= ka * lam for co, ka in v.hyps]
    pres = set(zip(W[0], W[1], p)); agr = {(0, 2): sum(a == b for a, b in zip(W[0], p)), (1, 2): sum(a == b for a, b in zip(W[1], p))}
    cuts = []
    for c in J['cuts']:
        cuts.append(c)
        if c.get('sym'): cuts += [v.image_cut(h, c) for h in J.get('auts', [])]
    st = collections.Counter()
    for c in cuts:
        pos, guards, used, hg = v.cut(c); v.cl.pop(); nodes = set(used) | {n for n, tau in pos}
        if nodes - {1}: st['cuts that involve conditional words (not evaluated)'] += 1; continue
        if not all(hold[int(h)] for h, x in c['eta'] if int(x) > 0): st['depth-1 cuts skipped: a used hypothesis fails at D0'] += 1; continue
        ok = any(tau in pres for n, tau in pos) or any(agr[tuple(g)] < t for g in guards); st['depth-1 cuts evaluated on the words'] += 1; st['of them FALSE (must be 0)'] += not ok
    I = dq.Inst([tuple(s) for s in J['S']], minagr=True, hyps=[({tuple(k): x for k, x in co}, ka) for co, ka in J['hyps']] + [({s: lam}, D0[s]) for s in sorted(D0)]); I.add_cov(0, req[:2], req[2]); I.finalize(); res, it = I.run(tlimit=60)
    print(json.dumps(dict(cert=f, level1=list(req), hypotheses_holding_at_D0='%d of %d' % (sum(hold), len(hold)), D0_in_region=all(hold), depth1_instance_at_D0=res, **st)))
