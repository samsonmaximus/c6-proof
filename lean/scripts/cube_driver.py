#!/usr/bin/env python3
"""cube_driver.py: the class (b) cube batches in Lean (lane L-LEAN-G, Stage 2).

  cube_driver.py list                 write data/census/cube_batches.tsv (the 216 certified batches
                                      whose records occur in certifiedCubes; data/census/cubes.txt)
  cube_driver.py run [-j 2] [IDX ...] process the batches not yet done (or the listed indices):
                                      export the certificate from lane L-QC's stored pool (lane
                                      exporter, md5 compared with LQC/results_cert.jsonl), LRAT
                                      proof for Lean's clause set, the two Lean modules
                                      Erdos811/Cert/Cubes/B<idx>Check.lean (no Mathlib, one
                                      native_decide) and B<idx>.lean (the batch theorem), build
                                      them (serialized by a lock), then delete the .json/.lrat/.cnf
                                      and truncate the module's C file (the proof text is in the
                                      .olean).  One JSON line per batch in
                                      prover/lanes/LLEANG/batches.jsonl (resumable).
                                      With E811_LOGDIR=DIR in the environment (a rebuild from a
                                      fresh clone, scripts/rebuild_from_clone.sh) the records go to
                                      DIR/cube_batches.jsonl instead, so that all 216 batches are
                                      processed again and the lane's records stay as they are; with
                                      E811_KEEP_MODULES=1 an existing module is never overwritten:
                                      the regenerated text is only compared with it (the record
                                      says 'same' or 'differs'; a differing text is saved next to
                                      the proof as .lake/cubes/regen_<module>.lean) and the
                                      existing module is built.
  cube_driver.py all                  write Erdos811/Cert/Cubes/All.lean and
                                      data/census/cube_hints.txt from the batches done.

Nothing produced here is trusted: the Lean checker re-derives the clause set from the
certificate and checks the LRAT proof; the cube list of each module is compared by the checker
with the cubes of the certificate; the records of certifiedCubes are matched with the cubes by
`cubeAgrees` in Lean.
"""
import sys, os, json, subprocess, time, re, shutil, resource, gzip
from multiprocessing import Pool

L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # lean/
REPO = os.path.dirname(L)
LANES = os.path.join(REPO, 'prover', 'lanes')
LQC = os.path.join(LANES, 'LQC')
OUT = os.path.join(L, '.lake', 'cubes')
TSV = os.path.join(L, 'data', 'census', 'cube_batches.tsv')
LOGDIR = os.environ.get('E811_LOGDIR')
LOG = os.path.join(LOGDIR, 'cube_batches.jsonl') if LOGDIR else os.path.join(LANES, 'LLEANG', 'batches.jsonl')
KEEP = os.environ.get('E811_KEEP_MODULES') == '1'
# the states of the PC runs ep[C-NZ]_* are in git only packed (pc_jobs/LQC_cover_pc/README.md)
PACKED = os.path.join(REPO, 'pc_jobs', 'LQC_cover_pc', 'results', 'packed')
MODDIR = os.path.join(L, 'Erdos811', 'Cert', 'Cubes')
LOCK = os.path.join(OUT, 'build.lock')
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ.get('PATH', ''))

# export settings of lane L-QC's engine per design (LQC/REPORT2.md §4; lean/scripts/make_m2_lrat.sh)
SETTINGS = {'L1': ('cq', {}), 'RG': ('cq3', {'CONDS': '0'}), 'RGL': ('cq3', {}),
            'S': ('cq3', {'KEYS': 'S', 'JOINS': '0'})}
# alternatives tried if the md5 differs (run `rg` mixes cuts of cq2 and cq3)
ALT = {'RG': [('cq2', {}), ('cq3', {})], 'S': [('cq3', {'KEYS': 'S'})], 'RGL': [('cq3', {'CONDS': '0'})]}
DEPTH = {'L1': 2, 'RG': 6, 'RGL': 6, 'S': 6}


def batches():
    rows = []
    for line in open(TSV):
        if line.startswith('#') or not line.strip():
            continue
        t = line.rstrip('\n').split('\t')
        rows.append(dict(idx=int(t[0]), tag=t[1], first=int(t[2]), last=int(t[3]), design=t[4],
                         depth=int(t[5]), md5=t[6], gids=[int(x) for x in t[7].split(',')]))
    return rows


def cmd_list():
    d = json.load(open(os.path.join(LANES, 'LAUD', 'cube_table.json')))
    byg = {c['gid']: c for c in d['cubes']}
    used = [tuple(map(int, l.split())) for l in open(os.path.join(L, 'data', 'census', 'cubes.txt')) if l.strip()]
    res = {json.loads(l)['name']: json.loads(l) for l in open(os.path.join(LQC, 'results_cert.jsonl'))}
    bat = {}
    for g, p, n in used:
        c = byg[g]
        assert (c['pos'], c['neg']) == (p, n)
        bat.setdefault(c['batches'][0], []).append(g)
    rows = []
    for b in d['batches']:
        k = '%s %d..%d' % (b['tag'], b['first'], b['last'])
        if k not in bat:
            continue
        r = res['%s cubes %d..%d' % (b['tag'], b['first'], b['last'])]
        assert r['certified']
        rows.append((b['tag'], b['first'], b['last'], b['design'], DEPTH[b['design']], r['cert_md5'], bat[k]))
    with open(TSV, 'w') as f:
        f.write('# idx tag first last design depth cert_md5 gids (written by scripts/cube_driver.py list)\n')
        for i, (t, a, z, des, dep, md5, gs) in enumerate(rows):
            f.write('%d\t%s\t%d\t%d\t%s\t%d\t%s\t%s\n' % (i, t, a, z, des, dep, md5, ','.join(map(str, gs))))
    print(len(rows), 'batches,', sum(len(r[6]) for r in rows), 'records')


def run(cmd, cwd=None, env=None, log=None):
    """Run cmd; return (wall, user+sys of children, maxrss MB, stdout)."""
    t0 = time.time()
    wrap = [sys.executable, os.path.join(L, 'scripts', 'timemem.py')] + cmd
    p = subprocess.run(wrap, cwd=cwd, env=env or ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = p.stdout
    m = re.search(r'TIMEMEM wall ([\d.]+) user ([\d.]+) sys ([\d.]+) maxrss_MB (\d+) exit (-?\d+)', out)
    if log:
        open(log, 'a').write(out)
    if not m or int(m.group(5)) != 0:
        raise RuntimeError('command failed: %s\n%s' % (' '.join(cmd), out[-3000:]))
    return float(m.group(1)), float(m.group(2)) + float(m.group(3)), int(m.group(4)), out


def export(b, log):
    name = 'cert_%s_%d_%d' % (b['tag'], b['first'], b['last'])
    out = os.path.join(OUT, name + '.json')
    work = os.path.join(OUT, 'work_%d' % b['idx'])
    os.makedirs(os.path.join(work, 'state_' + b['tag']), exist_ok=True)
    for f in ('cq.py', 'cq2.py', 'cq3.py'):
        shutil.copy(os.path.join(LQC, f), work)
    shutil.copy(os.path.join(L, 'scripts', 'lqc_export.py'), work)
    pool = os.path.join(work, 'state_' + b['tag'], 'pool.pkl')
    if not os.path.exists(pool):
        src = os.path.join(LQC, 'state_' + b['tag'], 'pool.pkl')
        if os.path.exists(src):
            os.symlink(src, pool)   # read only
        else:   # a PC run in a fresh clone: unpack the packed state into the scratch directory
            with gzip.open(os.path.join(PACKED, b['tag'], 'pool.pkl.gz'), 'rb') as g, open(pool + '.tmp', 'wb') as f:
                shutil.copyfileobj(g, f)
            os.replace(pool + '.tmp', pool)
    cf = os.path.join(work, 'cubes_%s.jsonl' % b['tag'])
    if not os.path.exists(cf):
        shutil.copy(os.path.join(LQC, 'cubes_%s.jsonl' % b['tag']), cf)
    tries = [SETTINGS[b['design']]] + ALT.get(b['design'], [])
    tot = 0.0; rss = 0
    for eng, extra in tries:
        env = dict(ENV, ENGINE=eng, **extra)
        w, cpu, mr, o = run(['nice', '-n', '10', sys.executable, 'lqc_export.py', b['tag'], out,
                             str(b['first']), str(b['last'])], cwd=work, env=env, log=log)
        tot += cpu; rss = max(rss, mr)
        m = re.search(r'exported by the lane engine: ([0-9a-f]{32})', o)
        if m and m.group(1) == b['md5']:
            shutil.rmtree(work, ignore_errors=True)
            return name, eng, extra, tot, rss
    raise RuntimeError('md5 mismatch for batch %d (%s) with all settings' % (b['idx'], name))


def zip_of(i):
    """Whether batch i stores its LRAT proof in the compact encoding of Erdos811/LratZ.lean.  The
    encoding was introduced during the first run; 12 modules of record (B000-B007, B031, B044, B080,
    B111) include the plain LRAT text.  An existing check module decides, a new one uses the encoding."""
    p = os.path.join(MODDIR, 'B%03dCheck.lean' % i)
    if os.path.exists(p):
        s = open(p).read()
        if 'include_str "../../../.lake/cubes/' in s and '.lratz"' not in s:
            return False
    return True


def write_module(path, text):
    """Write a generated module unless the file exists with the same text ('same').  With
    E811_KEEP_MODULES=1 an existing file with another text is kept and built as it is ('differs';
    the regenerated text is saved in .lake/cubes/ for comparison): a rebuild checks the modules of
    record, it does not replace them."""
    if os.path.exists(path):
        if open(path).read() == text:
            return 'same'
        if KEEP:
            open(os.path.join(OUT, 'regen_' + os.path.basename(path)), 'w').write(text)
            return 'differs'
        open(path, 'w').write(text)
        return 'changed'
    open(path, 'w').write(text)
    return 'new'


def lean_modules(b, name, hints, ZIP):
    J = json.load(open(os.path.join(OUT, name + '.json')))
    cell = lambda s: '(%d, %d)' % (s // 6, s % 6)
    cubes = ',\n   '.join('([%s],\n    [%s])' % (', '.join(map(cell, c['pos'])), ', '.join(map(cell, c['neg'])))
                          for c in J['cubes'])
    n = len(J['cubes']); i = b['idx']; d = b['depth']
    imp = 'import Erdos811.LratZ' if ZIP else 'import Erdos811.Engine.Cube'
    ext = 'lratz' if ZIP else 'lrat'
    chkfn = 'LratZ.checkCubesZ' if ZIP else 'checkCubes'
    lemma = 'cubeBatchExcludes_of_checkCubesZ' if ZIP else 'cubeBatchExcludes_of_checkCubes'
    desc = ('Batch of record `%s cubes %d..%d` of lane L-QC (design %s; `prover/lanes/LQC/results_cert.jsonl`,\n'
            'certificate md5 %s before the field `expect` is removed): %d cubes, %d base cuts,\n'
            '%d clause descriptors; coverage depth %d.  Records of `certifiedCubes` in this batch (gid): %s.'
            % (b['tag'], b['first'], b['last'], b['design'], b['md5'], n, len(J['cuts']), len(J['clauses']), d,
               ', '.join(str(g) for g in b['gids'])))
    chk = f'''/-
GENERATED by `lean/scripts/cube_driver.py` (lane L-LEAN-G) — do not edit.  The checker run for batch
B{i:03d} (no Mathlib is imported here, so that this module, which holds the only `native_decide` of
the batch, loads in a second).

{desc}

The certificate is regenerated from the stored pool of the run (lane exporter, md5 compared) into
`lean/.lake/cubes/{name}.json` and the LRAT proof into `lean/.lake/cubes/{name}.{ext}` by
`lean/scripts/cube_driver.py run {i}`; both are deleted after the build (their text is in the
`.olean`).
-/
{imp}

open Erdos811.Engine

namespace Erdos811.Cert.Cubes

/-- The {n} cubes of batch B{i:03d}: for each cube, the cells required present and the cells
required absent. -/
def cubes_b{i:03d} : List Cube :=
  [{cubes}]

def json_b{i:03d} : String := include_str "../../../.lake/cubes/{name}.json"

def lrat_b{i:03d} : String := include_str "../../../.lake/cubes/{name}.{ext}"

/-- The checker accepts the certificate of batch B{i:03d} with these cubes, coverage depth {d}. -/
theorem check_b{i:03d} : {chkfn} json_b{i:03d} lrat_b{i:03d} cubes_b{i:03d} {d} = true := by
  native_decide

end Erdos811.Cert.Cubes
'''
    thm = f'''/-
GENERATED by `lean/scripts/cube_driver.py` (lane L-LEAN-G) — do not edit.  The batch theorem of
batch B{i:03d} (paper Theorem 5.10).

{desc}
-/
import Erdos811.Census.Batch
import Erdos811.Cert.Cubes.B{i:03d}Check

namespace Erdos811.Cert.Cubes

/-- No pair of record of a rainbow-free, {d}-covering family of balanced words on a probability
space has a table matching one of the {n} cubes of batch B{i:03d} (`{b['tag']} cubes {b['first']}..{b['last']}`). -/
theorem excludes_b{i:03d} : Census.CubeBatchExcludes {d} cubes_b{i:03d} :=
  Census.{lemma} check_b{i:03d}

end Erdos811.Cert.Cubes
'''
    os.makedirs(MODDIR, exist_ok=True)
    hints['modules'] = [write_module(os.path.join(MODDIR, 'B%03dCheck.lean' % i), chk),
                        write_module(os.path.join(MODDIR, 'B%03d.lean' % i), thm)]
    # hints: the cube index of each record of the batch (untrusted; checked by `cubeAgrees`)
    mask = lambda l: sum(1 << s for s in l)
    idx = {}
    for k, c in enumerate(J['cubes']):
        idx.setdefault((mask(c['pos']), mask(c['neg'])), k)
    for g in b['gids']:
        p, q = hints['rec'][g]
        if (p, q) not in idx:
            raise RuntimeError('record %d not among the cubes of batch %d' % (g, i))
        hints['out'].append((g, idx[(p, q)]))
    return n, len(J['cuts']), len(J['clauses'])


def process(b):
    i = b['idx']
    name = 'cert_%s_%d_%d' % (b['tag'], b['first'], b['last'])
    log = os.path.join(OUT, 'log_%03d.txt' % i)
    rec = dict(idx=i, batch='%s %d..%d' % (b['tag'], b['first'], b['last']), design=b['design'],
               depth=b['depth'], records=len(b['gids']), start=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
    ZIP = zip_of(i)
    try:
        t0 = time.time()
        name, eng, extra, cpu_exp, rss_exp = export(b, log)
        rec.update(engine=eng, settings=extra, export_cpu=round(cpu_exp, 1), export_rss_MB=rss_exp)
        w, cpu, rss, o = run(['bash', os.path.join(L, 'scripts', 'make_cube_lrat.sh'),
                              os.path.join(OUT, name + '.json'), name], env=dict(ENV, OUT=OUT), log=log)
        m = re.search(r'TIMES \S+ emit (\S+) cadical (\S+) drat-trim (\S+) renumber (\S+) clauses (\d+) drat_bytes (\d+) lrat_bytes (\d+)', o)
        rec.update(lrat_cpu=round(cpu, 1), lrat_rss_MB=rss)
        if m:
            rec.update(emit=float(m.group(1)), cadical=float(m.group(2)), drat_trim=float(m.group(3)),
                       renumber=float(m.group(4)), clauses=int(m.group(5)), drat_bytes=int(m.group(6)),
                       lrat_bytes=int(m.group(7)))
        for ext in ('.cnf',):
            try: os.remove(os.path.join(OUT, name + ext))
            except FileNotFoundError: pass
        if ZIP:
            w2, cpu2, rss2, o2 = run([os.path.join(L, '.lake', 'lratz'), os.path.join(OUT, name + '.lrat'),
                                      os.path.join(OUT, name + '.lratz')], log=log)
            rec.update(lratz_bytes=os.path.getsize(os.path.join(OUT, name + '.lratz')), lratz_cpu=round(cpu2, 1))
            os.remove(os.path.join(OUT, name + '.lrat'))
        rec['json_bytes'] = os.path.getsize(os.path.join(OUT, name + '.json'))
        hints = dict(rec=REC, out=[])
        n, ncuts, ncl = lean_modules(b, name, hints, ZIP)
        rec.update(cubes=n, base_cuts=ncuts, descriptors=ncl, hints=hints['out'], modules=hints['modules'], zip=ZIP)
        mods = ['Erdos811.Cert.Cubes.B%03dCheck' % i, 'Erdos811.Cert.Cubes.B%03d' % i]
        w, cpu, rss, o = run(['flock', LOCK, 'nice', '-n', '10', 'lake', 'build'] + mods, cwd=L, log=log)
        bm = re.findall(r'Built (Erdos811\.Cert\.Cubes\.B\d+(?:Check)?) \(([\d.]+)(m?s)\)', o)
        rec.update(build_wall=round(w, 1), build_cpu=round(cpu, 1), build_rss_MB=rss,
                   module_times={k: (float(v) / 1000 if u == 'ms' else float(v)) for k, v, u in bm})
        ol = os.path.join(L, '.lake', 'build', 'lib', 'lean', 'Erdos811', 'Cert', 'Cubes', 'B%03dCheck.olean' % i)
        rec['olean_bytes'] = os.path.getsize(ol)
        ir = os.path.join(L, '.lake', 'build', 'ir', 'Erdos811', 'Cert', 'Cubes')
        for f in ('B%03dCheck.c' % i, 'B%03d.setup.json' % i, 'B%03dCheck.setup.json' % i, 'B%03d.c' % i):
            p = os.path.join(ir, f)
            if os.path.exists(p):
                open(p, 'w').close()
        for ext in ('.json', '.lratz' if ZIP else '.lrat'):
            os.remove(os.path.join(OUT, name + ext))
        rec.update(ok=True, total_wall=round(time.time() - t0, 1),
                   disk_free_GB=round(shutil.disk_usage(L).free / 2**30, 2))
    except Exception as e:
        rec.update(ok=False, error=str(e)[-2000:])
        for ext in ('.cnf', '.drat', '.raw.lrat'):   # scratch files of an interrupted step
            try: os.remove(os.path.join(OUT, name + ext))
            except FileNotFoundError: pass
        shutil.rmtree(os.path.join(OUT, 'work_%d' % i), ignore_errors=True)
    rec['end'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    with open(LOG, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print('batch', i, rec['batch'], 'ok' if rec.get('ok') else 'FAILED', rec.get('total_wall'), flush=True)
    return rec


def done():
    s = {}
    if os.path.exists(LOG):
        for l in open(LOG):
            r = json.loads(l)
            if r.get('ok'):
                s[r['idx']] = r
    return s


REC = {}


def load_rec():
    for l in open(os.path.join(L, 'data', 'census', 'cubes.txt')):
        t = l.split()
        if len(t) == 3:
            REC[int(t[0])] = (int(t[1]), int(t[2]))


def cmd_run(args):
    jobs = 2
    if args[:1] == ['-j']:
        jobs = int(args[1]); args = args[2:]
    os.makedirs(OUT, exist_ok=True); os.makedirs(os.path.dirname(LOG), exist_ok=True)
    subprocess.run(['gcc', '-O2', '-o', os.path.join(L, '.lake', 'lratz'), os.path.join(L, 'scripts', 'lratz.c')], check=True)
    load_rec()
    B = batches(); dn = done()
    sel = [b for b in B if (not args or b['idx'] in map(int, args)) and b['idx'] not in dn]
    print('to do', len(sel), 'batches', flush=True)
    with Pool(jobs) as p:
        for _ in p.imap(process_guarded, sel):
            pass


# stop before the disk fills (a batch needs up to 3 GB of scratch files, the ab20 ones; 1 GB otherwise)
STOP_FREE_GB = float(os.environ.get('E811_MIN_FREE_GB', '2.0'))


def process_guarded(b):
    if shutil.disk_usage(L).free / 2**30 < STOP_FREE_GB or os.path.exists(os.path.join(OUT, 'STOP')):
        print('skipped batch', b['idx'], '(disk below %.1f GB or STOP file)' % STOP_FREE_GB, flush=True)
        return None
    return process(b)


def cmd_all():
    B = {b['idx']: b for b in batches()}
    dn = done()
    idxs = sorted(dn)
    with open(os.path.join(L, 'data', 'census', 'cube_hints.txt'), 'w') as f:
        f.write('# gid position-in-cubeBatches cube-index (written by scripts/cube_driver.py all; untrusted)\n')
        for pos, i in enumerate(idxs):
            for g, ci in dn[i]['hints']:
                f.write('%d %d %d\n' % (g, pos, ci))
    imports = '\n'.join('import Erdos811.Cert.Cubes.B%03d' % i for i in idxs)
    lst = ',\n   '.join('(%d, cubes_b%03d)' % (B[i]['depth'], i) for i in idxs)
    alts = ' | '.join('rfl' for _ in idxs)
    proof = ('by\n  intro b hb\n  simp only [cubeBatches, List.mem_cons, List.not_mem_nil, or_false] at hb\n'
             '  rcases hb with %s\n  exacts [%s]' % (alts, ', '.join('⟨by decide, excludes_b%03d⟩' % i for i in idxs)))
    remaining = [b for k, b in sorted(B.items()) if k not in dn]
    rem = '\n'.join('  B%03d `%s cubes %d..%d` (%s, %d records)' % (b['idx'], b['tag'], b['first'], b['last'], b['design'], len(b['gids'])) for b in remaining) or '  (none)'
    ncov = sum(len(dn[i]['hints']) for i in idxs)
    final = '' if remaining else '''
/-- Every record of `certifiedCubes` is covered (a check on concrete data). -/
theorem certifiedCubes_covered : certifiedCubes.all cubeCovered = true := by
  native_decide

/-- **`ClassBCubesExcluded`** (paper Theorem 5.10 for the 216 certified batches of record). -/
theorem classBCubesExcluded : ClassBCubesExcluded :=
  fun c hc => excluded_of_cubeCovered (List.all_eq_true.mp certifiedCubes_covered c hc)
'''
    src = f'''/-
GENERATED by `lean/scripts/cube_driver.py all` (lane L-LEAN-G) — do not edit.

The formalized class (b) cube batches ({len(idxs)} of {len(B)}), and which records of
`certifiedCubes` they cover.  `cubeBatches_sound` collects the batch theorems; `cubeCovered c`
tests on concrete data that the record `c` agrees with a cube of a formalized batch (the hint, in
`data/census/cube_hints.txt`, only says where to look); `excluded_of_cubeCovered` is the
exclusion of such a record.

Batches not formalized:
{rem}
-/
import Erdos811.Census.Excluded
{imports}

namespace Erdos811.Cert.Cubes

open Erdos811.Engine Erdos811.Census

/-- The formalized batches, with their coverage depths. -/
def cubeBatches : List (ℕ × List Cube) :=
  [{lst}]

set_option maxRecDepth 100000 in
theorem cubeBatches_sound :
    ∀ b ∈ cubeBatches, b.1 ≤ 6 ∧ CubeBatchExcludes b.1 b.2 := {proof}

/-- The hints `gid ↦ (batch position, cube index)` (untrusted data). -/
def cubeHintArr : Array (Option (Nat × Nat)) :=
  (parseNatRows (include_str "../../../data/census/cube_hints.txt")).foldl
    (fun a r => match r with
      | [g, b, i] => if g < a.size then a.set! g (some (b, i)) else a
      | _ => a)
    (Array.replicate 10706 none)

/-- The record `c` agrees with the cube its hint names. -/
def cubeCovered (c : CubeRec) : Bool :=
  match cubeHintArr[c.gid]? with
  | some (some (b, i)) =>
    match cubeBatches[b]? with
    | some bt => match bt.2[i]? with
      | some cb => cubeAgrees c cb
      | none => false
    | none => false
  | _ => false

theorem excluded_of_cubeCovered {{c : CubeRec}} (h : cubeCovered c = true) :
    Excluded (cubeTables c) := by
  unfold cubeCovered at h
  split at h
  · rename_i b i _
    split at h
    · rename_i bt hbt
      split at h
      · rename_i cb hcb
        have hbt' : bt ∈ cubeBatches := List.mem_of_getElem? hbt
        have hs := cubeBatches_sound bt hbt'
        exact cubeExcluded_of_batch hs.1 hs.2 (List.mem_of_getElem? hcb) h
      · cases h
    · cases h
  · cases h

/-- Every record of `certifiedCubes` covered by a formalized batch is excluded. -/
theorem certifiedCubes_excluded_of_covered :
    ∀ c ∈ certifiedCubes, cubeCovered c = true → Excluded (cubeTables c) :=
  fun _ _ h => excluded_of_cubeCovered h

/-- {ncov} of the 7,129 records of `certifiedCubes` are covered by the formalized batches (a check
on concrete data). -/
theorem cubeCovered_count : (certifiedCubes.filter cubeCovered).length = {ncov} := by
  native_decide
{final}
end Erdos811.Cert.Cubes
'''
    open(os.path.join(MODDIR, 'All.lean'), 'w').write(src)
    print('All.lean:', len(idxs), 'batches;', len(remaining), 'remaining')


if __name__ == '__main__':
    c = sys.argv[1]
    if c == 'list':
        cmd_list()
    elif c == 'run':
        cmd_run(sys.argv[2:])
    elif c == 'all':
        cmd_all()
