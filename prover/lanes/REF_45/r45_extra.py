# r45_extra.py (REF_45): four small checks.
#  (i)   which M1 / M2 kills of record are also refuted WITHOUT the rule of record (-m) by the same F_std and image;
#        the -m refuted M2-table images are written as one batch per standard cell and DRAT-checked (my own S2 batches).
#  (ii)  S1 batches do not use the rule: three batches with every clause that mentions m, G or sel removed stay UNSAT.
#  (iii) md5 of the cut pools as recorded in the lane's records (cuts_md5).
#  (iv)  N = 6, brute force: list entries with 6 cells (permutation matrices) killed at S1: no word s with the pointed
#        row covered is hexagon-free with (u,v).
import json, os, pickle, hashlib, itertools, subprocess, time
import numpy as np
from pysat.solvers import Cadical153
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
SP = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/ref45'
CAD = ROOT + '/solvers/cadical/build/cadical'; DT = ROOT + '/solvers/drat-trim/drat-trim'
T = L.load_tables(LQH); sup = T['sup']; out = {}
def sline(o):
    for x in o.replace('\r', '\n').split('\n'):
        if x.startswith('s '): return x.strip()
    return 'none'
def run(txt, name, proof=True):
    fn = '%s/%s.cnf' % (SP, name); open(fn, 'w').write(txt)
    o = subprocess.run(['nice', '-n', '10', 'timeout', '900', CAD, '--no-binary', '-q', fn] + ([fn + '.drat'] if proof else []), capture_output=True, text=True).stdout
    res = sline(o); chk = 'none'
    if res == 's UNSATISFIABLE' and proof:
        chk = sline(subprocess.run(['nice', '-n', '10', 'timeout', '900', DT, fn, fn + '.drat', '-t', '800'], capture_output=True, text=True, errors='replace').stdout)
    for e in ('', '.drat'):
        if os.path.exists(fn + e): os.remove(fn + e)
    return res, chk
# ---- (i)
F3 = {'off': L.Std3((0, 1, 2), T['e3']['cuts_off']), 'diag': L.Std3((0, 0, 1), T['e3']['cuts_diag'])}
F4 = {'off': L.Std4((0, 1, 2, 3), T['e4']['cuts_off']), 'diag': L.Std4((0, 0, 1, 2), T['e4']['cuts_diag'])}
res_i = {}
for name, kind, level, std in (('M1_diag', 3, 2, 'diag'), ('M2_off', 4, None, 'off'), ('M2_diag', 4, None, 'diag')):
    F = F3[std] if kind == 3 else F4[std]; mvar = 109 if kind == 3 else F.m; nv = F.NV if kind == 3 else len(F.ids)
    s = Cadical153(bootstrap_with=F.clauses())
    idx = L.kills_of(T, kind, level, std); codes = (T['cell3'] if kind == 3 else T['row4'])[idx].astype(np.int64)
    ims = L.std_images(sup[idx], codes, kind); plus = minus = 0; keep = []
    for i, im in zip(idx, ims):
        a = [(1 + j) if (int(im) >> j) & 1 else -(1 + j) for j in range(36)]
        if not s.solve(assumptions=a + [mvar]): plus += 1
        if not s.solve(assumptions=a + [-mvar]): minus += 1; keep.append((int(i), int(im)))
    rec = dict(kills=len(idx), refuted_with_rule=plus, refuted_without_rule=minus)
    if keep:
        txt, top, ncl = L.batch_cnf(F.clauses(), nv, -mvar, [im for _, im in keep], (0, 1) if std == 'off' else (0, 0))
        r, c = run(txt, 'own_S2_' + std); rec.update(own_minus_m_batch=dict(supports=len(keep), md5=L.md5(txt), header='p cnf %d %d' % (top, ncl), result=r, check=c))
        rec['list_indices_refuted_without_rule'] = [i for i, _ in keep]
    res_i[name] = rec; print('(i)', name, {k: v for k, v in rec.items() if k != 'list_indices_refuted_without_rule'}, flush=True)
out['i'] = res_i
# ---- (ii)
recs = {ln: json.loads(l) for ln, l in enumerate(open(LQH + '/results_uni.jsonl'), 1)}
res_ii = []
for ln in (6, 43, 200):
    r = recs[ln]; std = r['std']; F = F3[std]
    idx = L.kills_of(T, 3, 1, std)[r['start']:r['start'] + r['kills']]; ims = L.std_images(sup[idx], T['cell3'][idx].astype(np.int64), 3)
    rulevars = set(range(109, 152))
    cl = [c for c in F.clauses() if not any(abs(l) in rulevars for l in c)]
    txt, top, ncl = L.batch_cnf(cl, F.NV, -109, ims, (0, 1) if std == 'off' else (0, 0))
    a, b = run(txt, 'norule_%d' % ln); res_ii.append(dict(line=ln, tag=r['tag'], clauses_removed=len(F.clauses()) - len(cl), result=a, check=b)); print('(ii)', res_ii[-1], flush=True)
out['ii'] = res_ii
# ---- (iii)
out['iii'] = {k: hashlib.md5(pickle.dumps([list(map(int, c)) for c in T['e3'][k]])).hexdigest() for k in ('cuts_off', 'cuts_diag')}
print('(iii)', out['iii'], set(r.get('cuts_md5') for r in recs.values() if r.get('std') == 'off' and 'cuts_md5' in r), set(r.get('cuts_md5') for r in recs.values() if r.get('std') == 'diag' and 'cuts_md5' in r))
# ---- (iv)
res_iv = []
six = [i for i in range(len(sup)) if bin(int(sup[i])).count('1') == 6]
for i in six:
    S = int(sup[i]); st3 = int(T['status3'][i]); st4 = int(T['status4'][i]); sc = L.is_sc(S)
    rec = dict(list_index=i, cells=[(k // 6, k % 6) for k in range(36) if (S >> k) & 1], sc=sc, status3=st3, status4=st4)
    if st3 == 1:
        code = int(T['cell3'][i]); a, b, c = code // 36, (code // 6) % 6, code % 6
        u = list(range(6)); v = [next(y for y in range(6) if (S >> (6 * x + y)) & 1) for x in range(6)]; x0 = a; assert v[x0] == b
        good = 0
        for s in itertools.permutations(range(6)):
            if s[x0] != c: continue
            hexa = False
            for (p, q, w) in ((u, v, s),):
                for x in range(6):
                    for y in range(6):
                        for z in range(6):
                            if len({p[x], w[x], p[y], q[y], q[z], w[z]}) == 6: hexa = True
            if not hexa: good += 1
        rec.update(pointing=(a, b, c), hexagon_free_words_s=good)
    res_iv.append(rec); print('(iv)', rec, flush=True)
out['iv'] = res_iv
json.dump(out, open(HERE + '/extra.json', 'w'), indent=1)
