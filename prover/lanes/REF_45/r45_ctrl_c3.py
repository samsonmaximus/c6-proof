# r45_ctrl_c3.py (REF_45): word-level sample of the kill tables (own encoder r45_wl.py), pointing of record.
# Pseudo-random kills with <= 18 cells; N0 = smallest of 12, 18, 24 at which the support is realisable; instances at
# N0 and N0 + 6.  Level S1: no rule; M1, M2: rule on.  Every instance must be UNSAT.
import sys, json, time, collections
import numpy as np
import r45lib as L, r45_wl as W
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
T = L.load_tables(LQH); sup = T['sup']; t0 = time.time(); cnt = collections.Counter(); bad = []; rows = []
pc = lambda m: bin(int(m)).count('1')
def n0(S):
    a = next(i for i in range(36) if (S >> i) & 1)
    for N in (12, 18, 24):
        if W.solve(N, S, (a // 6, a % 6), False, rf=False)[0] == 'SAT': return N
    return None
for name, kind, level, std, want in (('S1_off', 3, 1, 'off', 120), ('S1_diag', 3, 1, 'diag', 120), ('M1_diag', 3, 2, 'diag', 66), ('M2_off', 4, None, 'off', 6), ('M2_diag', 4, None, 'diag', 120)):
    idx = L.kills_of(T, kind, level, std); cand = [i for i in idx.tolist() if pc(sup[i]) <= 18]
    cand.sort(key=lambda i: (i * 104729 + 12345) % 1000003); got = 0
    for i in cand:
        if got == want: break
        S = int(sup[i]); N0 = n0(S)
        if N0 is None: cnt[name + ' not realisable at N <= 24'] += 1; continue
        code = int((T['cell3'] if kind == 3 else T['row4'])[i])
        pt = (code // 36, (code // 6) % 6, code % 6) if kind == 3 else (code // 216, (code // 36) % 6, (code // 6) % 6, code % 6)
        got += 1
        for N in (N0, N0 + 6):
            r = W.solve(N, S, pt, level != 1, timeout=300)[0]; cnt['%s %s' % (name, r)] += 1; rows.append((name, i, pt, N, r))
            if r != 'UNSAT': bad.append((name, i, pt, N, r)); print('NOT UNSAT', name, i, pt, N, r, flush=True)
    print(name, 'supports', got, dict(cnt), round(time.time() - t0, 1), flush=True)
json.dump(dict(counts=dict(cnt), not_unsat=bad, rows=rows), open(HERE + '/ctrl_c3.json', 'w'))
print('not UNSAT:', bad)
