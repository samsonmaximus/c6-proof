#!/usr/bin/env python3
"""sf_new.py (L-QT, round 6): sample-family closure pipeline for the classes of pc_jobs/LQT_resist_pc/jobs_new.jsonl (TPROOF section 13, Theorem 13.2).   python3 sf_new.py K N [limit]   (worker K of N)
 Per class (the order hypotheses of 12.2 everywhere):
   step 0   average word, six cases, NO hypothesis on t                       -> all INFEASIBLE: closed (kind AW0)
   step 1   average word on t >= 1.02 lam; if a case is FEASIBLE, on t >= 2.04 lam   -> threshold theta in {1.02, 2.04} with all six cases INFEASIBLE (else: open)
   step 2   t <= theta lam: one plain row-dichotomy pair (nscheme2.py, diagonal mode, trees none / T^ac, then full mode)        (kind AW+pair)
   step 3   if step 2 fails: the NOTE8 loop on the region t <= theta lam (one averaging functional, six files)                   (kind AW+AVG)
 Every certificate is run through both verifiers (ns_verify.py) and its form check (sf_stmt.py / ns_stmt.py) at once.  Records: sf_new.jsonl (one line per class), logs nscheme2_new_w<K>.jsonl.  Resumable."""
import sys, os, json, time, subprocess, glob
import numpy as np
import dq, sfam, sfam_aw, bary
HERE = sfam.HERE; CS = os.path.join(HERE, 'certs_sf'); LOG = os.path.join(HERE, 'sf_new.jsonl')
def aw_six(cls, S, hy, tag, tl=40):
    res = []; files = []
    for c in range(6):
        f = os.path.join(CS, 'c%d_%s_AW_s00c%d_none.json' % (cls, tag, c)); r = sfam.inst_aw(S, hy, (0, 0), c, 'AW', (), False, tl, f); res.append(r['result'][0]); files.append(os.path.basename(f) if r['cert'] else None)
        if r['result'] == 'FEASIBLE': res.append('|t=%.2f' % sum(v for k, v in r['D'].items() if k[0] == k[1])); break
    return ''.join(res), files
def check(files, kind):
    subprocess.run(['nice', '-n', '10', 'python3', os.path.join(HERE, 'ns_verify.py')] + files, capture_output=True)
    if kind == 'sf': subprocess.run(['python3', os.path.join(HERE, 'sf_stmt.py')] + files, capture_output=True)
    else: subprocess.run(['python3', os.path.join(HERE, 'ns_stmt.py')] + files, capture_output=True)
def pair(cls, rows, token, k, mode, budget):
    env = dict(os.environ, NS_LOG=os.path.join(HERE, 'nscheme2_new_w%d.jsonl' % k))
    p = subprocess.run(['nice', '-n', '10', 'python3', os.path.join(HERE, 'nscheme2.py'), 'c%d' % cls, rows, '20', 'mode=' + mode, 'sym', 'trees=none,ac', 'first', 'budget=%d' % budget, 'hyp=' + token, 'rtag=' + token], capture_output=True, text=True, env=env, cwd=HERE)
    for l in open(env['NS_LOG']):
        r = json.loads(l)
        if r.get('summary') and r['name'] == 'c%d' % cls and r['region'] == 'free_%ss' % token and r['closing']: return r['closing'][0]
    return None
if __name__ == '__main__':
    k, n = int(sys.argv[1]), int(sys.argv[2]); lim = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    J = [json.loads(l) for l in open(os.path.join(HERE, '..', '..', '..', 'pc_jobs', 'LQT_resist_pc', 'jobs_new.jsonl'))][:lim]
    for i, j in enumerate(J):
        if i % n != k: continue
        done = {json.loads(l)['cls'] for l in open(LOG)} if os.path.exists(LOG) else set()
        if j['cls'] in done: continue
        cls = j['cls']; S = sorted(dq.parse_S(j['rows'])); od = sfam_aw.order(S); t0 = time.time(); out = dict(cls=cls, rows=j['rows'], source=j['source'], forcing=j.get('forcing'), kind=None, steps={})
        if (0, 0) not in S: out['kind'] = 'SKIPPED: cell (0,0) not in the support'; open(LOG, 'a').write(json.dumps(out) + '\n'); continue
        r0, f0 = aw_six(cls, S, od, 'tfree'); out['steps']['AW_no_t'] = r0
        if r0 == 'IIIIII': check([os.path.join(CS, f) for f in f0], 'sf'); out.update(kind='AW0', aw=f0)
        else:
            th = None
            for token, tag in (('t1', 't1hi'), ('t', 'thi')):
                r1, f1 = aw_six(cls, S, od + [sfam.tok(S, tag)], tag); out['steps']['AW_' + tag] = r1
                if r1 == 'IIIIII': th = token; break
            if th is None: out['kind'] = 'OPEN: average word feasible on t >= 2.04 lam'
            else:
                check([os.path.join(CS, f) for f in f1], 'sf'); out.update(aw=f1, theta=('1.02' if th == 't1' else '2.04')); lo = th + 'lo'; pr = pair(cls, j['rows'], lo, k, 'diag', 70)
                if not pr: pr = pair(cls, j['rows'], lo, k, 'full', 200); out['steps']['pair_full'] = bool(pr)
                out['steps']['pair'] = bool(pr)
                if pr: check([os.path.join(HERE, 'certs', pr[0]), os.path.join(HERE, 'certs', pr[1])], 'ns'); out.update(kind='AW+pair', pair=list(pr))
                else:
                    hy = od + [sfam.tok(S, lo)]; b = bary.loop(S, hy, 'c%d' % cls, 90); out['steps']['loop'] = dict(status=b['status'], it=b.get('it'), pool=b.get('pool'), margin=b.get('margin', b.get('last_margin')))
                    if b['status'] == 'EXCLUDED':
                        TY = [(s[0], s[1], m) for s in S for m in range(6)]; g = [b['g'].get('%d%d%d' % t, 0) for t in TY]; row = bary.mkrow(g, TY, S, b['E']); fl = []; ok = True
                        for c in range(6):
                            f = os.path.join(CS, 'c%d_free_%ss_AVG_c%d.json' % (cls, lo, c)); res, m, D = bary.case(S, hy, c, TY, row, 60, f); ok = ok and res == 'INFEASIBLE' and os.path.exists(f); fl.append(os.path.basename(f))
                        if ok: check([os.path.join(CS, f) for f in fl], 'sf'); out.update(kind='AW+AVG', avg=fl, E=b['E'])
                        else: out['kind'] = 'OPEN: functional found but a case was not INFEASIBLE on export'
                    else:
                        out['kind'] = 'OPEN: no plain pair and loop ' + b['status']
                        if b['status'] == 'IN HULL': out['decomposition'] = b['decomposition'][:12]
        out['sec'] = round(time.time() - t0, 1); open(LOG, 'a').write(json.dumps(out) + '\n'); print(cls, out['kind'], out['steps'], out['sec'], flush=True)
