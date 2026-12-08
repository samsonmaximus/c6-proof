#!/usr/bin/env python3
"""transfer_s4c.py (L-QT, round 2; test asked by the lead, LEAD_PM/NOTE4.md section 2): "transfer" of L-QD's S4 certificate to the 4-leaf star WITH centre.
 Support S4c = S4 + (0,0).  Tree = the tree of LQD/certs/starlem_51_1234_c2_hand_vcol.json:  node 1: p covers a (5,5)-row in colour 1;
 six conditional nodes cov(node 1, (g,g,g), c3), g != c3 in {2,3,4}.  Hypotheses: those of the S4 certificate (D(0,g) >= D(0,1), D(g,0) >= D(1,0), g = 2,3,4)
 and D(0,0) <= lam / K.          python3 transfer_s4c.py TL K [K ...]        (K = 0: no bound on D(0,0))"""
import sys, os, json, time
import dq, grow
HERE = os.path.dirname(os.path.abspath(__file__)); S = sorted(dq.parse_S('11111./11..../1.1.../1..1../1...1./.....1')); tl = float(sys.argv[1])
base = []
for g in (2, 3, 4): base += [({(0, g): 1, (0, 1): -1}, 0), ({(g, 0): 1, (1, 0): -1}, 0)]
l2 = [((g, g, g), c3) for g in (2, 3, 4) for c3 in (2, 3, 4) if c3 != g]
for K in map(int, sys.argv[2:]):
    hy = base + ([({(0, 0): -K}, -1)] if K else []); tag = 'S4c_transfer_51_K%d' % K; t0 = time.time()
    res, rec = grow.grow(S, [((5, 5), 1)], hy, tl, tag=tag, l2={0: l2}, rounds=1, export=os.path.join(HERE, 'certs', tag + '.json'))
    h = rec['rounds'][-1]; out = dict(tag=tag, theta='1/%d' % K if K else 'none', design='(5,1) + 6 conditional nodes (tree of the S4 certificate)', result=h['result'], nodes=h['nodes'], cuts=h['cuts'], D=h.get('D'),
                                      cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
    if h['result'] == 'FEASIBLE':    # which nodes are active: re-run to read the LP solution
        I = dq.Inst(S, minagr=True, hyps=hy); p = I.add_cov(0, (5, 5), 1); qs = [I.add_cov(p, sig, c3) for sig, c3 in l2]; I.finalize(); r2, it = I.run(tlimit=tl)
        if r2 == 'FEASIBLE':
            sol = I.model['sol']; out['D_rerun'] = {'%d%d' % I.S[t]: round(v, 6) for t, v in sol[0].items()}
            out['p_types'] = sorted(([list(int(x) for x in I.T[p][t]), round(v, 6)] for t, v in sol.get(p, {}).items()), key=lambda z: -z[1])
            out['active_conditional_nodes'] = [[list(l2[i][0]), l2[i][1], round(sum(sol.get(q, {}).values()), 6)] for i, q in enumerate(qs) if sum(sol.get(q, {}).values()) > 1e-9]
    open(os.path.join(HERE, 'transfer.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
