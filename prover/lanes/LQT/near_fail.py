#!/usr/bin/env python3
"""near_fail.py (L-QT): just beyond the certified near region.  For the first threshold P at which the minimal infeasible weights of the
best triangle sum to more than 1, the three instances are run with a VALID weight vector (the minimal weights scaled down to sum <= 1);
the feasible point(s) returned by the engine (D and the measure of the word) are recorded: these are the points the rule does not exclude.
   python3 near_fail.py NAME 'rowstring' P g1 c1 g2 c2 g3 c3 k1 k2 k3 q      (k_i = minimal infeasible weight of link i at P, grid 1/q)"""
import sys, json, dq, tri, near_tri
name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); P = int(sys.argv[3]); col = tuple(map(int, sys.argv[4:10])); k = list(map(int, sys.argv[10:13])); q = int(sys.argv[13])
a = [x * q // sum(k) for x in k]; g = {1: col[0], 2: col[2], 3: col[4]}; c = {1: col[1], 2: col[3], 3: col[5]}; out = dict(name=name, theta=P, colours=col, minimal_weights=k, q=q, valid_weights_tried=a, instances=[])
for i in (1, 2, 3):
    j = tri.TGT[i]; rec, I = tri.run_one(S, near_tri.region(S, P), (g[i], g[i]), c[i], [(g[j], g[j])], g[j], a[i - 1], q, 'one', 120)
    d = dict(i=i, source='A_%d covered in colour %d' % (g[i], c[i]), target='A_%d' % g[j], weight='%d/%d' % (a[i - 1], q), result=rec['result'])
    if rec['result'] == 'FEASIBLE':
        d['D'] = rec['D']; d['off_diagonal_mass'] = round(sum(v for s_, v in rec['D'].items() if s_[0] != s_[1]), 4)
        d['w_differs_from_target_colour_on'] = round(sum(v for t, v in rec['mu1'].items() if t[0] == t[1] == str(g[j]) and t[2] != str(g[j])), 4); d['guards_true'] = rec['G']
    out['instances'].append(d)
print(json.dumps(out)); open('near_fail.jsonl', 'a').write(json.dumps(out) + '\n')
