# rclass3.py (L-QR round 3): the region scan of one support with the all-first-words designs.
#   For every orbit of pairs of active colours (cover "act"), in order:  L1 inside the region (cap CAP1);  if not INFEASIBLE, L2g inside the region (cap CAP2).
#   L2g contains every hand tree T(a,c) and every off-diagonal first word, so an L2g model restricts to a model of each of them (same D):
#   one FEASIBLE L2g run answers the whole scan of single trees in that region.
#   The support is left at the first region that does not close (unless 'all' is given).  One engine process at a time (sequential subprocesses).
#   python3 rclass3.py IDX CAP1 CAP2 [all] [designs=L1,L2g,L2x]        -> scratch class3.jsonl
import sys, json, subprocess, time
import rlist, rsum, rtree, rstat3
idx = int(sys.argv[1]); cap1 = float(sys.argv[2]); cap2 = float(sys.argv[3]); S = rlist.load('x')[idx]['S']; t0 = time.time()
designs = next((a[8:].split(',') for a in sys.argv[4:] if a.startswith('designs=')), ['L1', 'L2g']); out = dict(idx=idx, regions=[])
for P, orb in rsum.pair_orbits(S, None, 'act'):
    reg = 'act:%d,%d' % P; row = dict(region=reg, orbit=len(orb), runs=[])
    for dsg in designs:
        cap = cap1 if dsg == 'L1' else cap2
        subprocess.run(['nice', '-n', '10', 'timeout', str(int(cap + 120)), 'python3', 'rscan3.py', str(idx), reg, str(cap), 'fam=' + dsg, 'export', 'resume'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        r = [x for x in rstat3.recs() if x['tag'] == 'b%d_%s_%s' % (idx, reg.replace(':', '').replace(',', ''), dsg)]
        if not r: row['runs'].append([dsg, 'NO RECORD']); break
        r = r[-1]; row['runs'].append([dsg, r['result'], r['total_sec'], r['cuts'], r['nodes']])
        if r['result'] == 'INFEASIBLE': row['closed'] = dsg; row['cert'] = r.get('cert'); break
        if r['result'] == 'FEASIBLE': row['D'] = r['D']
    out['regions'].append(row)
    if 'closed' not in row and 'all' not in sys.argv: break
out['closed'] = len(out['regions']) == len(rsum.pair_orbits(S, None, 'act')) and all('closed' in r for r in out['regions']); out['sec'] = round(time.time() - t0, 1)
open(rtree.SCR + 'class3.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out)[:600], flush=True)
