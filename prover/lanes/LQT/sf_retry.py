#!/usr/bin/env python3
"""sf_retry.py: step 3 of sf_new.py (the NOTE8 loop on the region order + t <= theta lam) again for one class, with a larger iteration limit.  python3 sf_retry.py cls maxit.  Appends a new record to sf_new.jsonl."""
import sys, os, json, time, dq, sfam, sfam_aw, bary, sf_new
cls = int(sys.argv[1]); maxit = int(sys.argv[2]); rec = None
for l in open(sf_new.LOG):
    r = json.loads(l)
    if r['cls'] == cls: rec = r
S = sorted(dq.parse_S(rec['rows'])); lo = ('t1' if rec['theta'] == '1.02' else 't') + 'lo'; hy = sfam_aw.order(S) + [sfam.tok(S, lo)]; t0 = time.time(); b = bary.loop(S, hy, 'c%d' % cls, maxit)
rec['steps']['loop'] = dict(status=b['status'], it=b.get('it'), pool=b.get('pool'), margin=b.get('margin', b.get('last_margin')), maxit=maxit)
if b['status'] == 'EXCLUDED':
    TY = [(s[0], s[1], m) for s in S for m in range(6)]; g = [b['g'].get('%d%d%d' % t, 0) for t in TY]; row = bary.mkrow(g, TY, S, b['E']); fl = []; ok = True
    for c in range(6):
        f = os.path.join(sf_new.CS, 'c%d_free_%ss_AVG_c%d.json' % (cls, lo, c)); res, m, D = bary.case(S, hy, c, TY, row, 120, f); ok = ok and res == 'INFEASIBLE' and os.path.exists(f); fl.append(os.path.basename(f))
    if ok: sf_new.check([os.path.join(sf_new.CS, f) for f in fl], 'sf'); rec.update(kind='AW+AVG', avg=fl, E=b['E'])
    else: rec['kind'] = 'OPEN: functional found but a case was not INFEASIBLE on export'
else:
    rec['kind'] = 'OPEN: no plain pair and loop ' + b['status']
    if b['status'] == 'IN HULL': rec['decomposition'] = b['decomposition'][:14]; rec['residual'] = b.get('residual')
rec['sec_retry'] = round(time.time() - t0, 1); open(sf_new.LOG, 'a').write(json.dumps(rec) + '\n'); print(cls, rec['kind'], rec['steps']['loop'], rec['sec_retry'], flush=True)
