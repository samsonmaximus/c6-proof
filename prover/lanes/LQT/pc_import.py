#!/usr/bin/env python3
"""pc_import.py: take the KILLED C1 instances of the PC job list (pc_jobs/LQT_resist_pc/results/res_w*.jsonl), copy their two certificates to certs/pc_<name>, run both verifiers (ns_verify.py)
 and the form check (ns_stmt.py), and record the pairs in pc_import.jsonl (read by ns_reg_table.py).  Resumable."""
import os, json, glob, shutil, subprocess, gzip
HERE = os.path.dirname(os.path.abspath(__file__)); RES = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'pc_jobs', 'LQT_resist_pc', 'results')); LOG = os.path.join(HERE, 'pc_import.jsonl')
done = {json.loads(l)['id'] for l in open(LOG)} if os.path.exists(LOG) else set()
for f in sorted(glob.glob(os.path.join(RES, 'res_w*.jsonl'))):
    for l in open(f):
        r = json.loads(l)
        if r['kind'] != 'C1' or r['result'] != 'INFEASIBLE' or not r.get('cert') or not r.get('cert_C2') or r['id'] in done: continue
        c1, c2 = 'pc_' + r['cert'], 'pc_' + r['cert_C2']
        for a, b in ((r['cert'], c1), (r['cert_C2'], c2)):
            src = os.path.join(RES, 'certs', a)
            if os.path.exists(src): shutil.copyfile(src, os.path.join(HERE, 'certs', b))
            else:  # the PC gzips large certificates (lead fix, 29 Nov 2026)
                with gzip.open(src + '.gz', 'rb') as fi, open(os.path.join(HERE, 'certs', b), 'wb') as fo: shutil.copyfileobj(fi, fo)
        subprocess.run(['nice', '-n', '10', 'python3', os.path.join(HERE, 'ns_verify.py'), os.path.join(HERE, 'certs', c1), os.path.join(HERE, 'certs', c2)], capture_output=True)
        p = subprocess.run(['python3', os.path.join(HERE, 'ns_stmt.py'), os.path.join(HERE, 'certs', c1), os.path.join(HERE, 'certs', c2)], capture_output=True, text=True); s = json.loads(p.stdout.splitlines()[-1])
        out = dict(id=r['id'], cls=r['cls'], region=r['region'], C1=c1, C2=c2, stmt_ok=s['ok'], stmt_hyps=s.get('hyps'), extra=s.get('extra'), tree=r['tree'], cuts=r['cuts'], sec=r['sec']); open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
