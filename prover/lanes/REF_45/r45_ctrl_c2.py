# r45_ctrl_c2.py (REF_45): follow-up of control (c) for the two non-killed supports.
import json, time
import numpy as np
from pysat.solvers import Cadical153
import r45lib as L, r45_wl as W
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
T = L.load_tables(LQH); res = json.load(open(LQH + '/residue_final.json')); out = []; t0 = time.time()
F3d = L.Std3((0, 0, 1), T['e3']['cuts_diag']); s3d = Cadical153(bootstrap_with=F3d.clauses())
F3o = L.Std3((0, 1, 2), T['e3']['cuts_off']); s3o = Cadical153(bootstrap_with=F3o.clauses())
def type_level(S, pt, mpos):
    im = int(L.std_images([S], [36 * pt[0] + 6 * pt[1] + pt[2]], 3)[0]); s = s3d if pt[0] == pt[1] else s3o
    return 'SAT' if s.solve(assumptions=[(1 + j) if (im >> j) & 1 else -(1 + j) for j in range(36)] + [109 if mpos else -109]) else 'UNSAT'
# residue 0, pointing (4,4;5): word level UNSAT at N = 12, 18.  Larger N, and the type-level answer of my encoder.
S = res[0]['mask']
for pt in ((4, 4, 5), (5, 5, 4)):
    rec = dict(label='residue_0', pointing=pt, type_level_plus_m=type_level(S, pt, True), type_level_minus_m=type_level(S, pt, False), word_level={})
    for N in (12, 18, 24, 30, 36, 42, 48, 60):
        r, Wd = W.solve(N, S, pt, True, timeout=300); rec['word_level'][N] = r
        if r == 'SAT': rec['model_N%d' % N] = [''.join(map(str, w)) for w in Wd]; break
    out.append(rec); print(json.dumps(rec), round(time.time() - t0, 1), flush=True)
# residue 45 (pure 5-leaf star), needs N >= 30
S = res[45]['mask']
for pt in ((0, 1, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (0, 1, 2, 3), (1, 1, 0, 2), (1, 1, 2, 3)):
    rec = dict(label='residue_45_pure_star', pointing=pt, word_level={})
    if len(pt) == 3: rec['type_level_plus_m'] = type_level(S, pt, True)
    for N in (30, 36):
        r, Wd = W.solve(N, S, pt, True, timeout=300); rec['word_level'][N] = r
        if r == 'SAT': rec['model_N%d' % N] = [''.join(map(str, w)) for w in Wd]
    out.append(rec); print(json.dumps(rec), round(time.time() - t0, 1), flush=True)
json.dump(out, open(HERE + '/ctrl_c2.json', 'w'), indent=1)
