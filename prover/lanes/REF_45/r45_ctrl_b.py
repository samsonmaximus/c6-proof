# r45_ctrl_b.py (REF_45): control (b).  For 10 batches: take one support of the batch, drop from F_std every cut clause
# that is ACTIVE for its image I (all S-guards of the clause are cells of I; the other cut clauses are satisfied by
# the S-assignment I and cannot matter for this support), and check
#   (1) F_std + I + (+-m) is UNSAT (the single kill), in memory;
#   (2) F_std minus the active cuts + I + (+-m) is SAT  ("the support is then not excluded"), in memory;
#   (3) the batch CNF minus the active cuts: CaDiCaL binary; SAT expected.
import sys, os, json, subprocess, time
import numpy as np
from pysat.solvers import Cadical153
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
SP = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/ref45'
CAD = ROOT + '/solvers/cadical/build/cadical'
T = L.load_tables(LQH)
recs = {}
for ln, l in enumerate(open(LQH + '/results_uni.jsonl'), 1):
    r = json.loads(l)
    if r.get('kind') in ('unified-batch', 'unified4-batch'): recs[ln] = r
# ten batches: M1, M2 off, two M2 diag, three S1 off, three S1 diag  (file line numbers of results_uni.jsonl)
CHOICE = [(5, 10), (15, 3), (14, 77), (7, 40), (6, 1500), (33, 7), (42, 500), (43, 0), (150, 2999), (264, 1234)]
out = []
for ln, pos in CHOICE:
    r = recs[ln]
    if r['kind'] == 'unified-batch':
        kind, level, std = 3, r['level'], r['std']; mpos = (level == 2)
        F = L.Std3((0, 1, 2) if std == 'off' else (0, 0, 1), T['e3']['cuts_' + std]); base = F.base; cuts = F.cutcl; nv = F.NV; mvar = 109
        full = F.clauses()
    else:
        kind, level, std = 4, None, r['std']; mpos = True
        F = L.Std4((0, 1, 2, 3) if std == 'off' else (0, 0, 1, 2), T['e4']['cuts_' + std]); full = F.clauses(); ci = set(F.cut_idx)
        base = [c for k, c in enumerate(full) if k not in ci]; cuts = [full[k] for k in F.cut_idx]; nv = len(F.ids); mvar = F.m
    idx = L.kills_of(T, kind, level, std)[r['start']:r['start'] + r['kills']]
    codes = (T['cell3'] if kind == 3 else T['row4'])[idx].astype(np.int64)
    ims = L.std_images(T['sup'][idx], codes, kind); I = int(ims[pos])
    active = [k for k, c in enumerate(cuts) if all((I >> (-l - 1)) & 1 for l in c if l < 0 and -l <= 36)]
    act = set(active)
    kept = base + [c for k, c in enumerate(cuts) if k not in act]
    units = [(1 + j) if (I >> j) & 1 else -(1 + j) for j in range(36)] + [mvar if mpos else -mvar]
    s1 = Cadical153(bootstrap_with=full); single_full = s1.solve(assumptions=units)
    s2 = Cadical153(bootstrap_with=kept); single_nocut = s2.solve(assumptions=units)
    # no cut clause at all (pure Boolean part)
    s3 = Cadical153(bootstrap_with=base); single_base = s3.solve(assumptions=units)
    stdcell = (0, 1) if std == 'off' else (0, 0)
    txt, top, ncl = L.batch_cnf(kept, nv, mvar if mpos else -mvar, ims, stdcell)
    fn = '%s/ctrlb_%d.cnf' % (SP, ln); open(fn, 'w').write(txt)
    o = subprocess.run(['nice', '-n', '10', 'timeout', '600', CAD, '-q', fn], capture_output=True, text=True).stdout
    res = [x for x in o.split('\n') if x.startswith('s ')]; res = res[0] if res else 'none'
    tj = None
    if res == 's SATISFIABLE':
        model = set()
        for x in o.split('\n'):
            if x.startswith('v '): model |= {int(v) for v in x[2:].split()}
        true_t = [k for k in range(len(ims)) if (nv + 1 + k) in model]
        tj = (pos in true_t, len(true_t))
    os.remove(fn)
    rec = dict(line=ln, tag=r['tag'], position=pos, list_index=int(idx[pos]), image=I, cuts=len(cuts), active_cuts=len(active),
               single_with_all_cuts=('SAT' if single_full else 'UNSAT'), single_without_active_cuts=('SAT' if single_nocut else 'UNSAT'),
               single_without_any_cut=('SAT' if single_base else 'UNSAT'), batch_without_active_cuts=res, model_t=tj)
    out.append(rec); print(json.dumps(rec), flush=True)
json.dump(out, open(HERE + '/ctrl_b.json', 'w'), indent=1)
