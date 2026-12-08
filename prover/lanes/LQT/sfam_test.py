import sys, os, json, dq, sfam, nscheme2 as ns
S = sorted(dq.parse_S('11111./.11.../1.1.../1..1../1...1./.....1')); hy = [({(3, 3): 1, (4, 4): -1}, 0)]; out = []
# (i) C2 of class 63 with MC on node 1
I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, (2, 2), 4); I.add_mrow(n, {(5, 5, 5): -1}, {}); sfam.add_mc(I); out.append(('C2+MC', sfam.finish(I, 60, 'certs/t13_c63_C2_mc.json', {'MC'})))
# (ii) C1 of class 63 with T^ac and MC on the conditional nodes
I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, (5, 5), 3); I.add_mrow(n, ns.ntypes(S, ((0, (0, 1)), (1, (0, 1)))), {})
for sig, c3 in ns.tree_nodes('ac', (5, 5), 3, set(S)): I.add_cov(n, sig, c3)
sfam.add_mc(I, skip=[n]); out.append(('C1+tree MC', sfam.finish(I, 120, 'certs/t13_c63_C1_mc.json', {'MC'})))
# (iii) average word, requirement colour inside the cell, region t >= 2.04 lam
for c in (5, 0): out.append(('AW (55,%d)' % c, sfam.inst_aw(S, hy + [sfam.t_hyp(S)], (5, 5), c, 'AW', (), False, 60, 'certs/t13_c63_aw55_%d.json' % c)))
for k, r in out: print(k, r['result'], r['cuts'], r['nodes'], r['cert'], r['sec'], ' '.join('%s=%.2f' % x for x in sorted((r['D'] or {}).items())))
