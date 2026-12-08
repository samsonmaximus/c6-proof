#!/usr/bin/env python3
"""val_ns.py (L-QT, round 4): WORD-LEVEL cross-check of row-dichotomy certificates at explicit small tables (Evidence only; small N proves nothing for all N).
 Same encoder as val_star.py (L-QD's wl.py + unit clauses for the zero row).  Tables: the K integer tables with support S, line sums lam (smallest lam first),
 that satisfy the hypotheses of the certificate, in lexicographic order.
   full = the certificate's instance (expected UNSAT);  tree_without_row = same nodes without the zero row;  node1_with_row = node 1 only, with the row.
   python3 val_ns.py cert.json TMO K [lam_max]"""
import sys, json, os, itertools
import val_star_lib as vs
def tables(S, hyps, lam):
    S = sorted(S); out = []
    def rec(i, D, rs, cs):
        if len(out) >= 400: return
        if i == len(S):
            if all(x == lam for x in rs) and all(x == lam for x in cs) and all(sum(co * D[tuple(c)] for c, co in h) >= kap * lam for h, kap in hyps): out.append(dict(D))
            return
        a, b = S[i]
        last_in_row = not any(s[0] == a for s in S[i + 1:])
        for v in range(1, lam - max(rs[a], cs[b]) + 1):
            if last_in_row and rs[a] + v != lam: continue
            D[(a, b)] = v; rs[a] += v; cs[b] += v; rec(i + 1, D, rs, cs); rs[a] -= v; cs[b] -= v
        D.pop((a, b), None)
    rec(0, {}, [0] * 6, [0] * 6); return out
f = sys.argv[1]; J = json.load(open(f)); tmo = int(sys.argv[2]); K = int(sys.argv[3]); lmax = int(sys.argv[4]) if len(sys.argv) > 4 else 8
S = [tuple(s) for s in J['S']]; forb = [tuple(t[0]) for r in J['mrows'] for t in r['tco']]; assert all(t[1] == -1 for r in J['mrows'] for t in r['tco']) and all(r['node'] == 1 and not r['dco'] for r in J['mrows'])
n = 0
for lam in range(2, lmax + 1):
    for Dd in tables(S, J['hyps'], lam):
        if n >= K: break
        D = [[Dd.get((a, b), 0) for b in range(6)] for a in range(6)]; n += 1
        full = vs.solve(J, D, forb, tmo, 'vn_full'); norow = vs.solve(J, D, [], tmo, 'vn_norow'); lvl1 = vs.solve(dict(J, nodes=J['nodes'][:2]), D, forb, tmo, 'vn_lvl1') if len(J['nodes']) > 2 else full
        out = dict(cert=os.path.basename(f), lam=lam, N=6 * lam, D=D, full=full[0], full_sec=full[1], unit_clauses=full[2], tree_without_row=norow[0], node1_with_row=lvl1[0])
        open('val_ns.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'D'}), ''.join(str(D[a][a]) for a in range(6)), flush=True)
