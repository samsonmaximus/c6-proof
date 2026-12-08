#!/usr/bin/env python3
"""round3.py (L-QC, round 3): the ONE further process next to the two cover workers.  Sequential loop:
  a. UNKNOWN classes of the depth-1 runs (capped at 60 CPU-s) that are neither covered nor FEASIBLE anywhere: depth-1 engine with
     cap 600 CPU-s (run unk2), certified;
  b. NEW depth-1 survivors (FEASIBLE at depth 1 in some run, not among the 399 classes of residue_399.json, which lane L-QT owns):
     universal design S (run s8, cq3.py KEYS=S JOINS=0, cap 200 CPU-s), certified; then universal design RG (run rg3, cq3.py
     CONDS=0, cap 100 CPU-s) on those S did not kill, certified;
  c. residue_new_round3.json: one row per new survivor in the row format of residue_depth2.json ("Certified killed" only for
     classes inside a cube of a certified batch, recount by covercheck);
  d. stop when both cover workers have ended and nothing is pending; then final_count.py and combined.py.
  python3 round3.py [once]"""
import json, os, subprocess, time, glob, sys, collections
import numpy as np
import lookup, vc
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/'
BASE = ['small', 'ab20', 'six2', 'fs', 'unk', 'opensample']; D2 = ['rgtest', 'rg', 'rgl', 's6', 's7', 's8', 'rg3']
M, idx, sh, fo = lookup.load(); V = vc.vc_all(M); names = ['6', '51', '42', '411', '222']
OLD = np.zeros(len(M), dtype=bool); OLD[[e['cls'] for e in json.load(open('residue_399.json'))]] = True
def log(*a):
    open(SC + 'round3.log', 'a').write(time.strftime('%H:%M:%S ') + ' '.join(str(x) for x in a) + '\n')
def d1tags(): return BASE + sorted(t[6:] for t in glob.glob('state_ep*')) + (['unk2'] if os.path.exists('state_unk2') else [])
def load(tag):
    for _ in range(5):
        try: return np.load('state_%s/status.npy' % tag)
        except Exception: time.sleep(2)
    return None
def survey():
    feas = np.zeros(len(M), dtype=bool); unk = feas.copy(); cov = feas.copy()
    for t in d1tags():
        s = load(t)
        if s is not None: feas |= s == -1; unk |= s == -2; cov |= s > 0
    cov2 = np.zeros(len(M), dtype=bool)
    for t in D2:
        if os.path.exists('state_%s/status.npy' % t):
            s = load(t)
            if s is not None: cov2 |= s > 0
    return feas, unk, cov, cov2
def st(tag): return load(tag) if os.path.exists('state_%s/status.npy' % tag) else np.zeros(len(M), dtype=np.int64)
def row(i): return dict(cls=int(i), mask=int(M[i]), shape=names[sh[i]], forcing=bool(fo[i]), cells=bin(int(M[i])).count('1'), vc=int(V[i]))
def run(env, args, logname):
    e = dict(os.environ); e.update(env); log('run', env, ' '.join(args))
    with open(SC + logname, 'a') as f: subprocess.run(['nice', '-n', '10', sys.executable] + args, env=e, stdout=f, stderr=subprocess.STDOUT)
def certmap():
    cert = collections.defaultdict(list)
    for l in open('results_cert.jsonl'):
        r = json.loads(l)
        if r.get('certified'): cert[r['tag']].append((r['first_cube'], r['last_cube']))
    return cert
def covered(tags):
    cert = certmap(); f = SC + 'r3_cubes.txt'; n = 0
    with open(f, 'w') as fh:
        for t in tags:
            if os.path.exists('cubes_%s.jsonl' % t):
                for l in open('cubes_%s.jsonl' % t):
                    c = json.loads(l)
                    if any(a <= c['cube'] <= b for a, b in cert[t]): fh.write('%d %d\n' % (c['pos'], c['neg'])); n += 1
    if n == 0: return np.zeros(len(M), dtype=bool)
    subprocess.run(['./covercheck', 'classb_all.bin', f, f + '.bin'], capture_output=True); return np.fromfile(f + '.bin', dtype=np.uint8).astype(bool)
def lastverdict(tag):
    out = {}
    if os.path.exists('results_cover_%s.jsonl' % tag):
        for l in open('results_cover_%s.jsonl' % tag): r = json.loads(l); out[r['cls']] = r['verdict']
    return out
def write_rows(new):
    cS = covered(['s6', 's7', 's8']); cR = covered(['rgtest', 'rg', 'rg3']); cL = covered(['rgl']); vS = lastverdict('s8'); vR = lastverdict('rg3'); rows = []
    for i in np.nonzero(new)[0]:
        r = row(i); r['design_RG'] = 'Certified killed' if cR[i] else vR.get(int(i), 'not run'); r['design_RGL'] = 'Certified killed' if cL[i] else 'not run'
        r['design_S'] = 'Certified killed' if cS[i] else vS.get(int(i), 'not run'); r['words_at_RG_level'] = False; r['words_file'] = None
        k = [d for d in ('S', 'RG', 'RGL') if r['design_' + d] == 'Certified killed']
        if k: r['depth2'] = 'Certified killed at depth 2 (first by design %s)' % k[0]
        elif r['design_S'] == 'not run' and r['design_RG'] == 'not run': r['depth2'] = 'not processed at depth 2'
        elif 'KILLED' in (r['design_S'], r['design_RG']): r['depth2'] = 'killed by a cube that is not certified'
        else: r['depth2'] = 'resists the designs run on it (engine verdicts FEASIBLE / UNKNOWN)'
        rows.append(r)
    json.dump(rows, open('residue_new_round3.tmp.json', 'w'), indent=0); os.replace('residue_new_round3.tmp.json', 'residue_new_round3.json')
    c = collections.Counter(r['depth2'] for r in rows); log('residue_new_round3.json', len(rows), dict(c)); return rows
def step():
    feas, unk, cov, cov2 = survey(); work = False
    # a. UNKNOWN retry
    u2 = st('unk2'); todo = unk & ~feas & ~cov & ~cov2 & (u2 == 0)
    if todo.any():
        json.dump([row(i) for i in np.nonzero(todo)[0]], open('residue_unk_order.json', 'w')); work = True
        run(dict(MERGE=','.join(d1tags() + D2), SKIPUNK='0', BOOST='20'), ['cover.py', 'unk2', 'file:residue_unk_order.json', '100000', '600'], 'unk2.log')
        run({}, ['certify.py', 'unk2', '250'], 'certify_unk2.log'); feas, unk, cov, cov2 = survey()
    # b. new survivors: design S, then design RG
    new = feas & ~OLD; s8 = st('s8'); todo = new & (s8 == 0)
    if todo.any():
        json.dump([row(i) for i in np.nonzero(todo)[0]], open('residue_new_order_s.json', 'w')); work = True
        run(dict(ENGINE='cq3', KEYS='S', JOINS='0', SKIPFEAS='0', SKIPUNK='0', BOOST='20'), ['cover.py', 's8', 'file:residue_new_order_s.json', '100000', '200'], 's8.log')
        run(dict(ENGINE='cq3', KEYS='S', JOINS='0'), ['certify.py', 's8', '60'], 'certify_s8.log')
    s8 = st('s8'); r3 = st('rg3'); todo = new & (s8 < 0) & (r3 == 0)
    if todo.any():
        json.dump([row(i) for i in np.nonzero(todo)[0]], open('residue_new_order_rg.json', 'w')); work = True
        run(dict(ENGINE='cq3', CONDS='0', SKIPFEAS='0', SKIPUNK='0', BOOST='20'), ['cover.py', 'rg3', 'file:residue_new_order_rg.json', '100000', '100'], 'rg3.log')
        run(dict(ENGINE='cq3', CONDS='0'), ['certify.py', 'rg3', '100'], 'certify_rg3.log')
    write_rows(new)
    openn = int((~(cov | feas | unk | cov2)).sum()); log('survey: covered d1', int(cov.sum()), 'FEASIBLE', int(feas.sum()), 'new', int(new.sum()), 'UNKNOWN', int((unk & ~feas & ~cov).sum()), 'open', openn)
    return work, openn
if __name__ == '__main__':
    while True:
        work, openn = step()
        if len(sys.argv) > 1: break
        workers = subprocess.run(['pgrep', '-f', 'epochs2.sh'], capture_output=True, text=True).stdout.strip()
        if not workers and not work:
            w2, openn = step()
            if not w2: break
        if not work: time.sleep(600)
    tags = [t for t in d1tags() if t in certmap()]; open('final_tags.txt', 'w').write(' '.join(tags) + '\n')
    with open(SC + 'final_count_round3.txt', 'w') as f: subprocess.run([sys.executable, 'final_count.py'] + tags, stdout=f, stderr=subprocess.STDOUT)
    with open(SC + 'combined_round3.txt', 'w') as f: subprocess.run([sys.executable, 'combined.py'], stdout=f, stderr=subprocess.STDOUT)
    log('round3 finished; open', openn)
