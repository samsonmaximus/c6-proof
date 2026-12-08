#!/usr/bin/env python3
"""pc_count.py (lead): state of the bulk cover over all runs present in this directory.   python3 pc_count.py
Prints: classes; covered by a cube of some run; of these, covered by a run whose batches are all certified;
FEASIBLE at depth 1 and not covered; undecided only; not yet processed."""
import numpy as np, glob, os, json, collections
os.chdir(os.path.dirname(os.path.abspath(__file__)))
certc = collections.defaultdict(set)
if os.path.exists('results_cert.jsonl'):
    for l in open('results_cert.jsonl'):
        l = l.strip()
        if not l: continue
        try: r = json.loads(l)
        except Exception: continue
        if r.get('certified'): certc[r.get('tag')].update(range(r['first_cube'], r['last_cube'] + 1))
cov = feas = unk = None; pending = []
for d in sorted(glob.glob('state_*')):
    f = d + '/status.npy'
    if not os.path.exists(f): continue
    s = np.load(f); tag = d[6:]
    if cov is None: cov = np.zeros(len(s), bool); feas = cov.copy(); unk = cov.copy()
    cov |= s > 0; feas |= s == -1; unk |= s == -2
    used = set((np.unique(s[s > 0]) - 1).tolist())
    if used - certc[tag]: pending.append('%s(%d)' % (tag, len(used - certc[tag])))
n = len(cov)
print('classes', n)
print('covered by some run', int(cov.sum()), '(%.2f %%)' % (100.0 * cov.sum() / n))
print('FEASIBLE at depth 1, not covered', int((feas & ~cov).sum()))
print('undecided only', int((unk & ~cov & ~feas).sum()))
print('not yet processed', int((~cov & ~feas & ~unk).sum()))
print('runs with cubes that have no certified batch yet (cubes):', ' '.join(pending) or 'none')
