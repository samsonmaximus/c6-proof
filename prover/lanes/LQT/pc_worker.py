#!/usr/bin/env python3
"""pc_worker.py (L-QT): worker of the PC job pc_jobs/LQT_resist_pc (row-dichotomy instances this machine could not decide).  No absolute path: everything is relative to this file;
 optional environment: LQT_SC (scratch directory for the verifier's CNF/proof files), CADICAL, DRATTRIM (only for the verification step of the smoke test and of `verify`).
   python3 pc_worker.py run K N [new]  worker K of N (with 'new': the second list jobs_new.jsonl, one job per class, results res_new_w<k>.jsonl): runs the jobs of jobs.jsonl whose index is K mod N, in list order; skips job ids already present in results/res_w*.jsonl (resumable)
   python3 pc_worker.py one ID [CAP]   one job by id, optionally with another cap in seconds (test; writes results/res_wone.jsonl, delete it afterwards)
   python3 pc_worker.py smoke          known closures (classes 62 and 63): must print SMOKE OK
   python3 pc_worker.py verify         tqverify.py on every certificate in results/certs (needs CADICAL, DRATTRIM, LQT_SC)
 Job kinds (one JSON object per line in jobs.jsonl):
   C1   : one instance C1 of Proposition 12.2 (TPROOF 12.1): cls, rows, hyps ['xy+..>=zw', ..], Z, a, conds [[side, [e, f]], ..], tree, cap (seconds), c2 [[T, c, r], ..] (the partner C2 instances).
          INFEASIBLE -> the certificate of C1 and of the first partner C2 are written to results/certs/.    FEASIBLE -> the feasible table D is recorded (final verdict).
   scan : one run of nscheme2.py on one region (args), with its own log results/scan_<id>.jsonl; certificates of a closing pair go to results/certs/.
 Only zero rows (no D-part) and plain coverage nodes are used: no triangle-rule row."""
import sys, os, json, time, glob, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); JOB = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'pc_jobs', 'LQT_resist_pc')); RES = os.path.join(JOB, 'results'); CERTS = os.path.join(RES, 'certs')
os.makedirs(CERTS, exist_ok=True); os.environ['NS_CERTS'] = CERTS; os.environ.setdefault('NS_LOG', os.path.join(RES, 'scan_default.jsonl'))
sys.path.insert(0, HERE)
import dq, grow_run, nscheme2 as ns
PFX = 'res_w'                                                # result files: res_w<k>.jsonl (first list), res_new_w<k>.jsonl (list jobs_new.jsonl)
def done_ids():
    out = set()
    for f in glob.glob(os.path.join(RES, PFX + '*.jsonl')):
        for l in open(f):
            try: out.add(json.loads(l)['id'])
            except Exception: pass
    return out
def run_C1(j):
    S = sorted(dq.parse_S(j['rows'])); hy = [grow_run.parse(S, h) for h in j['hyps']]; Z = tuple(j['Z']); cd = tuple((s, tuple(p)) for s, p in j['conds']); t0 = time.time()
    tag = '%s_C1_z%sa%d_%s_%s' % (j['id'], ns.cs(Z), j['a'], ns.cstr(cd), j['tree'].replace('+', '')); res, cuts, nodes, D = ns.C1(S, hy, Z, j['a'], cd, j['tree'], j['cap'], export=os.path.join(CERTS, tag + '.json'))
    out = dict(id=j['id'], kind='C1', cls=j['cls'], region=j.get('region'), hyps=j['hyps'], Z=list(Z), a=j['a'], conds=j['conds'], tree=j['tree'], cap=j['cap'], result=res, cuts=cuts, nodes=nodes, D=D, cert=None, cert_C2=None, sec=round(time.time() - t0, 1))
    if res == 'INFEASIBLE' and os.path.exists(os.path.join(CERTS, tag + '.json')):
        out['cert'] = tag + '.json'
        for T, c, r in j.get('c2', []):
            t2 = '%s_C2_t%sc%d_z%sr%d' % (j['id'], ns.cs(tuple(T)), c, ns.cs(Z), r); r2, _ = ns.C2(S, hy, tuple(T), c, Z, r, 300, export=os.path.join(CERTS, t2 + '.json'))
            if r2 == 'INFEASIBLE' and os.path.exists(os.path.join(CERTS, t2 + '.json')): out['cert_C2'] = t2 + '.json'; break
    return out
def run_scan(j):
    t0 = time.time(); env = dict(os.environ, NS_LOG=os.path.join(RES, 'scan_%s.jsonl' % j['id']), NS_CERTS=CERTS)
    try: p = subprocess.run([sys.executable, os.path.join(HERE, 'nscheme2.py')] + j['args'], capture_output=True, text=True, env=env, cwd=HERE, timeout=j['cap']); lines = p.stdout.splitlines(); err = p.stderr[-300:] if p.returncode else None
    except subprocess.TimeoutExpired as e: lines = (e.stdout or b'').decode(errors='replace').splitlines() if isinstance(e.stdout, bytes) else (e.stdout or '').splitlines(); err = 'timeout at cap'
    cl = [l for l in lines if 'CLOSING' in l or 'already done' in l]
    return dict(id=j['id'], kind='scan', cls=j['cls'], args=j['args'], cap=j['cap'], closing_lines=cl, closed=any('CLOSING: [(' in l or 'closed = True' in l for l in cl), error=err, sec=round(time.time() - t0, 1))
def run_class(j):
    """one class: the hypothesis-free row-dichotomy scan (with the WLOG order), diagonal mode, then full mode if nothing closes; trees none and T^ac.  Log results/scan_<id>.jsonl."""
    t0 = time.time(); log = os.path.join(RES, 'scan_%s.jsonl' % j['id']); env = dict(os.environ, NS_LOG=log, NS_CERTS=CERTS); runs = []; closed = False; err = None
    for mode, budget in (('diag', j['budget_diag']), ('full', j['budget_full'])):
        left = j['cap'] - (time.time() - t0)
        if left < 30: break
        try: p = subprocess.run([sys.executable, os.path.join(HERE, 'nscheme2.py'), 'c%d' % j['cls'], j['rows'], str(j['tl']), 'mode=' + mode, 'sym', 'trees=none,ac', 'first', 'budget=%d' % min(budget, left)], capture_output=True, text=True, env=env, cwd=HERE, timeout=left); err = p.stderr[-300:] if p.returncode else err
        except subprocess.TimeoutExpired: err = 'timeout at cap in mode ' + mode
        su = None
        if os.path.exists(log):
            for l in open(log):
                r = json.loads(l)
                if r.get('summary') and r['mode'] == mode: su = r
        if su: runs.append(dict(mode=mode, closing=su['closing'][:1], c2_infeasible=su['c2_infeasible'], c2_total=su['c2_total'], c1_candidates=su['c1_candidates'], c1_runs=su['c1_runs'], c1_unknown=su['c1_unknown'], budget_hit=su['budget_hit'], order=su['hyps'], feasible_example=su['feasible_example'], sec=su['sec'])); closed = bool(su['closing'])
        if closed: break
    return dict(id=j['id'], kind='class', cls=j['cls'], rows=j['rows'], source=j.get('source'), forcing=j.get('forcing'), closed=closed, closed_in=(runs[-1]['mode'] if closed else None), cert=(runs[-1]['closing'][0][0] if closed else None), cert_C2=(runs[-1]['closing'][0][1] if closed else None), runs=runs, error=err, sec=round(time.time() - t0, 1))
def run_job(j, k):
    out = run_C1(j) if j['kind'] == 'C1' else run_class(j) if j['kind'] == 'class' else run_scan(j)
    open(os.path.join(RES, '%s%s.jsonl' % (PFX, k)), 'a').write(json.dumps(out) + '\n'); print(json.dumps({x: y for x, y in out.items() if x not in ('D', 'closing_lines', 'runs', 'rows')}), flush=True); return out
def verify():
    sc = os.environ.get('LQT_SC'); assert sc and os.environ.get('CADICAL') and os.environ.get('DRATTRIM'), 'set LQT_SC, CADICAL, DRATTRIM'; os.makedirs(sc, exist_ok=True); ok = True
    for f in sorted(glob.glob(os.path.join(CERTS, '*.json'))):
        p = subprocess.run([sys.executable, os.path.join(HERE, 'tqverify.py'), f, sc], capture_output=True, text=True); r = {}
        for l in p.stdout.splitlines():
            if l.startswith('{'): r = json.loads(l)
        good = r.get('result') == 's UNSATISFIABLE' and r.get('header_ok') and r.get('check') in ('s VERIFIED', 'not needed: empty clause from a verified cut'); ok = ok and good
        open(os.path.join(RES, 'verify_pc.jsonl'), 'a').write(json.dumps(dict(cert=os.path.basename(f), md5=r.get('cert_md5'), header=r.get('header'), result=r.get('result'), check=r.get('check'), ok=good)) + '\n'); print(os.path.basename(f), r.get('header'), r.get('result'), r.get('check'), 'OK' if good else 'FAILED', flush=True)
    return ok
def smoke():
    R62 = '11.11./.11.../1.1.../1..1../1...1./.....1'; R63 = '11111./.11.../1.1.../1..1../1...1./.....1'; ok = True
    for cls, rows, tree in ((62, R62, 'none'), (63, R63, 'ac')):
        j = dict(id='smoke%d' % cls, kind='C1', cls=cls, rows=rows, hyps=['33>=44'], Z=[5, 5], a=3, conds=[[0, [0, 1]], [1, [0, 1]]], tree=tree, cap=240, c2=[[[2, 2], 4, 5]]); o = run_job(j, 'smoke')
        good = o['result'] == 'INFEASIBLE' and o['cert'] and o['cert_C2']; ok = ok and bool(good)
        if good:                                              # same instance as the stored certificate (support, hypotheses, nodes, zero row); the cuts may differ
            st = json.load(open(os.path.join(HERE, 'certs', 'c%d_frees_C1_z55a3_u01v01_%s.json' % (cls, tree)))); nw = json.load(open(os.path.join(CERTS, o['cert'])))
            same = all(st[x] == nw[x] for x in ('S', 'minagr', 'hyps', 'nodes', 'mrows')); print('class', cls, 'instance identical to the stored certificate:', same, '| cuts stored/new', len(st['cuts']), len(nw['cuts'])); ok = ok and same
    if os.environ.get('CADICAL') and os.environ.get('DRATTRIM') and os.environ.get('LQT_SC'): ok = verify() and ok
    else: print('CADICAL / DRATTRIM / LQT_SC not set: certificates written, verification skipped')
    print('SMOKE OK' if ok else 'SMOKE FAILED'); return ok
if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'smoke': sys.exit(0 if smoke() else 1)
    if cmd == 'verify': sys.exit(0 if verify() else 1)
    new = 'new' in sys.argv[2:]; args = [a for a in sys.argv[2:] if a != 'new']         # 'new' selects the second list jobs_new.jsonl and the result files res_new_w<k>.jsonl
    if new: PFX = 'res_new_w'
    J = [json.loads(l) for l in open(os.path.join(JOB, 'jobs_new.jsonl' if new else 'jobs.jsonl'))]
    if cmd == 'one':                                         # test: python3 pc_worker.py one ID [CAP] [new]
        j = [j for j in J if j['id'] == args[0]][0]
        if len(args) > 1: j['cap'] = int(args[1])
        run_job(j, 'one')
    elif cmd == 'run':
        k, n = int(args[0]), int(args[1])
        for i, j in enumerate(J):
            if i % n == k and j['id'] not in done_ids(): run_job(j, k)
        print('worker', k, 'finished its list', flush=True)
