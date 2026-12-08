# r45_ctrl_d.py (REF_45): the 54 class (a) supports not killed by the tables, all pointings, my encoder, pools of record.
# Expected (lane's tables): no pointing refuted at S1, M1 (3 words) or M2 (4 words, +m).
import json, itertools, collections
import numpy as np
from pysat.solvers import Cadical153
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
T = L.load_tables(LQH); res = json.load(open(LQH + '/residue_final.json'))
F3 = {'off': L.Std3((0, 1, 2), T['e3']['cuts_off']), 'diag': L.Std3((0, 0, 1), T['e3']['cuts_diag'])}
F4 = {'off': L.Std4((0, 1, 2, 3), T['e4']['cuts_off']), 'diag': L.Std4((0, 0, 1, 2), T['e4']['cuts_diag'])}
S3 = {k: Cadical153(bootstrap_with=F.clauses()) for k, F in F3.items()}; S4 = {k: Cadical153(bootstrap_with=F.clauses()) for k, F in F4.items()}
cnt = collections.Counter(); refuted = []
for r in res:
    S = r['mask']; cells = [(k // 6, k % 6) for k in range(36) if (S >> k) & 1]
    for (a, b) in cells:
        std = 'diag' if a == b else 'off'; oth = [c for c in range(6) if c not in (a, b)]
        for c in oth:
            im = int(L.std_images([S], [36 * a + 6 * b + c], 3)[0]); A = [(1 + j) if (im >> j) & 1 else -(1 + j) for j in range(36)]
            ok = S3[std].solve(assumptions=A + [109]); cnt['3-word +m ' + ('SAT' if ok else 'UNSAT')] += 1
            if not ok: refuted.append((r['index'], (a, b, c), 'M1'))
        for c1, c2 in itertools.combinations(oth, 2):
            im = int(L.std_images([S], [216 * a + 36 * b + 6 * c1 + c2], 4)[0]); A = [(1 + j) if (im >> j) & 1 else -(1 + j) for j in range(36)]
            ok = S4[std].solve(assumptions=A + [F4[std].m]); cnt['4-word +m ' + ('SAT' if ok else 'UNSAT')] += 1
            if not ok: refuted.append((r['index'], (a, b, c1, c2), 'M2'))
print(dict(cnt), 'refuted:', refuted)
json.dump(dict(counts=dict(cnt), refuted=refuted), open(HERE + '/ctrl_d.json', 'w'), indent=1)
