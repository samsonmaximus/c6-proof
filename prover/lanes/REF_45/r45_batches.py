# r45_batches.py (REF_45): regenerate every batch of LQH/results_uni.jsonl (kinds unified-batch, unified4-batch) with
# my own encoder (r45lib.py), compare the md5 with the lane's record, run CaDiCaL (DRAT) and drat-trim on MY file.
# Resumable: a batch with a complete record in REF_45/batches.jsonl is skipped.
#   nice -n 10 python3 r45_batches.py PART NPARTS [ORDER]      (PART = 0..NPARTS-1; ORDER = 'big' puts large batches first)
# Writes only to REF_45/ and to the scratch directory.
import sys, os, json, time, subprocess
import numpy as np
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
SP = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/ref45'
CAD = ROOT + '/solvers/cadical/build/cadical'; DT = ROOT + '/solvers/drat-trim/drat-trim'
part, nparts = int(sys.argv[1]), int(sys.argv[2])
OUT = HERE + '/batches.jsonl'
def done():
    d = set()
    if os.path.exists(OUT):
        for l in open(OUT):
            try: r = json.loads(l)
            except Exception: continue
            if r.get('complete'): d.add(r['line'])
    return d
recs = []
for ln, l in enumerate(open(LQH + '/results_uni.jsonl'), 1):
    r = json.loads(l)
    if r.get('kind') in ('unified-batch', 'unified4-batch'): recs.append((ln, r))
assert len(recs) == 261
T = L.load_tables(LQH)
cache = {}
def table(kind, level, std):
    key = (kind, level, std)
    if key not in cache:
        idx = L.kills_of(T, kind, level, std)
        codes = (T['cell3'] if kind == 3 else T['row4'])[idx].astype(np.int64)
        ims = L.std_images(T['sup'][idx], codes, kind)
        cache[key] = (idx, ims)
    return cache[key]
fcache = {}
def fstd(kind, std):
    key = (kind, std)
    if key not in fcache:
        if kind == 3:
            F = L.Std3((0, 1, 2) if std == 'off' else (0, 0, 1), T['e3']['cuts_' + std]); fcache[key] = (F.clauses(), F.NV, F.M_VAR, F.ncuts)
        else:
            F = L.Std4((0, 1, 2, 3) if std == 'off' else (0, 0, 1, 2), T['e4']['cuts_' + std]); fcache[key] = (F.clauses(), len(F.ids), F.m, F.ncuts)
    return fcache[key]
def sline(out):
    for x in out.replace('\r', '\n').split('\n'):
        if x.startswith('s '): return x.strip()
    return 'none'
d = done(); todo = [(ln, r) for k, (ln, r) in enumerate(recs) if ln not in d and k % nparts == part]
if len(sys.argv) > 3 and sys.argv[3] == 'big': todo.sort(key=lambda x: -x[1]['kills'])
print('part', part, 'todo', len(todo), flush=True)
for ln, r in todo:
    t0 = time.time()
    if r['kind'] == 'unified-batch': kind, level, std = 3, r['level'], r['std']; mpos = (level == 2)
    else: kind, level, std = 4, None, r['std']; mpos = True
    idx, ims = table(kind, level, std); s, k = r['start'], r['kills']
    idx_b = idx[s:s + k]; ims_b = ims[s:s + k]; assert len(idx_b) == k, (len(idx_b), k)
    cls, nv, mvar, ncuts = fstd(kind, std)
    stdcell = (0, 1) if std == 'off' else (0, 0)
    txt, top, ncl = L.batch_cnf(cls, nv, mvar if mpos else -mvar, ims_b, stdcell)
    my_md5 = L.md5(txt); fn = '%s/b%d_%d.cnf' % (SP, ln, os.getpid())
    open(fn, 'w').write(txt); infile = sum(1 for x in txt.split('\n')[1:] if x.endswith(' 0'))
    tb = time.time()
    o = subprocess.run(['nice', '-n', '10', 'timeout', '1500', CAD, '--no-binary', '-q', fn, fn + '.drat'], capture_output=True, text=True).stdout
    res = sline(o); ts = time.time(); chk = 'none'; pb = os.path.getsize(fn + '.drat') if os.path.exists(fn + '.drat') else 0
    if res == 's UNSATISFIABLE':
        o = subprocess.run(['nice', '-n', '10', 'timeout', '1500', DT, fn, fn + '.drat', '-t', '1400'], capture_output=True, text=True, errors='replace').stdout
        chk = sline(o)
    rec = dict(line=ln, tag=r['tag'], kind=kind, level=level, std=std, m=('+m' if mpos else '-m'), start=s, kills=k, ncuts=ncuts,
               my_md5=my_md5, lane_md5=r['md5'], md5_equal=(my_md5 == r['md5']), header='p cnf %d %d' % (top, ncl), lane_header=r['header'],
               header_clauses=ncl, clauses_in_file=infile, header_ok=(ncl == infile), result=res, check=chk, proof_bytes=pb,
               first_index=int(idx_b[0]), last_index=int(idx_b[-1]),
               build_s=round(tb - t0, 1), solve_s=round(ts - tb, 1), check_s=round(time.time() - ts, 1), complete=True)
    open(OUT, 'a').write(json.dumps(rec) + '\n')
    print(ln, r['tag'], k, rec['md5_equal'], rec['header_ok'], res, chk, rec['solve_s'], rec['check_s'], flush=True)
    for e in ('', '.drat'):
        if os.path.exists(fn + e): os.remove(fn + e)
print('part', part, 'finished', flush=True)
