#!/usr/bin/env python3
"""pc_status.py: progress of the PC job LQT_resist_pc (reads jobs.jsonl and results/res_w*.jsonl)."""
import os, json, glob, collections, sys
NEW = 'new' in sys.argv[1:]
HERE = os.path.dirname(os.path.abspath(__file__)); JOB = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'pc_jobs', 'LQT_resist_pc'))
J = [json.loads(l) for l in open(os.path.join(JOB, 'jobs_new.jsonl' if NEW else 'jobs.jsonl'))]; R = {}
for f in glob.glob(os.path.join(JOB, 'results', ('res_new_w' if NEW else 'res_w') + '*.jsonl')):
    for l in open(f):
        try: r = json.loads(l); R[r['id']] = r
        except Exception: pass
ids = {j['id'] for j in J}; done = [R[i] for i in ids if i in R]
print('jobs', len(J), 'done', len(done), 'left', len(J) - len(done))
print('C1 verdicts:', dict(collections.Counter(r['result'] for r in done if r['kind'] == 'C1')), '| scans closed:', sum(1 for r in done if r['kind'] == 'scan' and r['closed']), 'of', sum(1 for r in done if r['kind'] == 'scan'))
for r in done:
    if (r['kind'] == 'C1' and r['result'] == 'INFEASIBLE') or (r['kind'] == 'scan' and r['closed']): print('KILLED', r['id'], 'class', r['cls'], r.get('region') or r.get('args'), r.get('cert'), r.get('cert_C2'), (r.get('closing_lines') or [''])[-1][:160])
if NEW:
    cl = [r for r in done if r.get('closed')]; print('classes closed:', len(cl), '(diagonal mode %d, full mode %d)' % (sum(1 for r in cl if r['closed_in'] == 'diag'), sum(1 for r in cl if r['closed_in'] == 'full')), '| not closed:', len(done) - len(cl), '| with errors:', sum(1 for r in done if r.get('error')))
    print('closed:', sorted(r['cls'] for r in cl)); print('not closed:', sorted(r['cls'] for r in done if not r.get('closed')))
