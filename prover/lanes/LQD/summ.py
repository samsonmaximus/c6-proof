# summ.py (L-QD): tables for the class (b) sample.
import json, collections, glob, os
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd'
R = {}
for f in sorted(glob.glob(SCR + '/classb_L1*.jsonl')):
    for l in open(f):
        r = json.loads(l)
        if r['idx'] not in R or R[r['idx']]['result'] in ('UNKNOWN', 'ERROR'): R[r['idx']] = r
ver = {}
if os.path.exists('results_dq.jsonl'):
    for l in open('results_dq.jsonl'):
        r = json.loads(l); ver[r['cert']] = r
def cls(r):
    if r['result'] != 'INFEASIBLE': return r['result']
    return 'killed, one word' if not r['stat'].get('stage3') else 'killed, coupled'
T = collections.defaultdict(collections.Counter)
for r in R.values(): T[(r['info']['comps'], r['info']['cls'])][cls(r)] += 1; T[('all', '')][cls(r)] += 1
cols = ['killed, one word', 'killed, coupled', 'FEASIBLE', 'UNKNOWN', 'ERROR']
print('done', len(R), 'of 200')
print('| shape | class | n | ' + ' | '.join(cols) + ' |'); print('|---|---|---|' + '---|' * len(cols))
for k in sorted(T): print('| %s | %s | %d | ' % (k[0], k[1], sum(T[k].values())) + ' | '.join(str(T[k][c]) for c in cols) + ' |')
kills = [r for r in R.values() if r['result'] == 'INFEASIBLE']
nv = sum(1 for r in kills if ver.get('classb_%d_L1.json' % r['idx'], {}).get('check') == 's VERIFIED' and ver['classb_%d_L1.json' % r['idx']]['header_ok'])
print('kills', len(kills), 'certified (verifier + DRAT VERIFIED)', nv)
print('feasible idx', sorted(r['idx'] for r in R.values() if r['result'] == 'FEASIBLE'), 'unknown idx', sorted(r['idx'] for r in R.values() if r['result'] == 'UNKNOWN'))
json.dump({str(k): v for k, v in R.items()}, open('classb_sample200_results.json', 'w'))
