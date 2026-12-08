#!/usr/bin/env python3
"""std_driver.py: the class (a) standard-instance batches in Lean (lane L-LEAN-STD).

  std_driver.py plan                 write data/std/batches.tsv and data/std/cubes/sNNN.txt from the
                                     cube covers in .lake/std/cubes/ (std_cubes.py), the forcing cubes
                                     (lean/Erdos811/QA/FData.lean, = lean_qa's) and the listed supports
  std_driver.py run [-j N] [IDX ...] process the batches not yet done (or the listed ones): DIMACS
                                     of Lean's clause set (`stdengine dimacs`), CaDiCaL, drat-trim -L,
                                     renumbering, the compact encoding (lratz), the two modules
                                     Erdos811/Cert/ClassA/S<idx>Check.lean (no Mathlib, one
                                     native_decide) and S<idx>.lean (the batch theorem), build them
                                     (serialized by lean/.lake/cubes/build.lock), delete the proof and
                                     truncate the C files.  One JSON line per batch in
                                     prover/lanes/LLEANSTD/batches.jsonl (resumable).  With
                                     E811_LOGDIR=DIR in the environment (a rebuild from a fresh
                                     clone, scripts/rebuild_from_clone.sh) the records go to
                                     DIR/std_batches.jsonl instead, and with E811_KEEP_MODULES=1
                                     an existing module is compared with the regenerated text and
                                     never overwritten (as in cube_driver.py).
  std_driver.py redo REASON IDX...   mark batches as to be redone (their proofs are deleted, so a change
                                     of a module they import needs new proofs)
  std_driver.py all                  write Erdos811/Cert/ClassA/All.lean from the batches done.

Nothing produced here is trusted: Lean re-derives the clause set from the cut pool and the cubes
and checks the LRAT proof; the coverage of the records and cubes of lean_qa's lists is computed in
Lean.
"""
import sys, os, json, subprocess, time, re, shutil
from multiprocessing import Pool

L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # lean/
REPO = os.path.dirname(L)
SOLV = os.path.join(REPO, 'solvers')
OUT = os.path.join(L, '.lake', 'std')
TSV = os.path.join(L, 'data', 'std', 'batches.tsv')
CUBEDIR = os.path.join(L, 'data', 'std', 'cubes')
LOGDIR = os.environ.get('E811_LOGDIR')
LOG = os.path.join(LOGDIR, 'std_batches.jsonl') if LOGDIR else os.path.join(REPO, 'prover', 'lanes', 'LLEANSTD', 'batches.jsonl')
KEEP = os.environ.get('E811_KEEP_MODULES') == '1'
MODDIR = os.path.join(L, 'Erdos811', 'Cert', 'ClassA')
LOCK = os.path.join(L, '.lake', 'cubes', 'build.lock')
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ.get('PATH', ''))
NICE = ['nice', '-n', '10', 'taskset', '-c', '2,3']

# tables: name -> (kind, rule, pool def, pool file)
KINDS = {
    'S1diag': ('3:0,0,1', 0, 'pool3diag', 'pool3_diag.txt'),
    'S1off': ('3:0,1,2', 0, 'pool3off', 'pool3_off.txt'),
    'M1': ('3:0,0,1', 1, 'pool3diag', 'pool3_diag.txt'),
    'M2diag': ('4:0,0,1,2', 1, 'pool4diag', 'pool4_diag.txt'),
    'M2off': ('4:0,1,2,3', 1, 'pool4off', 'pool4_off.txt'),
    'AFoffL1': ('3:0,1,2', 0, 'af3off', 'af3_off.txt'),
    'AFdiagL1': ('3:0,0,1', 0, 'af3diag', 'af3_diag.txt'),
    'AFdiagL2': ('3:0,0,1', 1, 'af3diag', 'af3_diag.txt'),
    'S2diag': ('4:0,0,1,2', 0, 'pool4diag', 'pool4_diag.txt'),
    'S2off': ('4:0,1,2,3', 0, 'pool4off', 'pool4_off.txt'),
}
TAGFILE = {'S1diag': 0, 'S1off': 1, 'M1': 2, 'M2diag': 3, 'M2off': 4}
BATCH = {'S1diag': 300, 'S1off': 300, 'M1': 300, 'M2diag': 100, 'M2off': 100}


def batches():
    rows = []
    if not os.path.exists(TSV):
        return rows
    for line in open(TSV):
        if line.startswith('#') or not line.strip():
            continue
        t = line.rstrip('\n').split('\t')
        rows.append(dict(idx=int(t[0]), table=t[1], n=int(t[2]), md5=t[3], note=t[4] if len(t) > 4 else ''))
    return rows


def write_batch(rows, table, cubes, note):
    idx = len(rows)
    os.makedirs(CUBEDIR, exist_ok=True)
    p = os.path.join(CUBEDIR, 's%03d.txt' % idx)
    with open(p, 'w') as f:
        for a, b in cubes:
            f.write('%d %d\n' % (a, b))
    import hashlib
    rows.append(dict(idx=idx, table=table, n=len(cubes), md5=hashlib.md5(open(p, 'rb').read()).hexdigest(), note=note))


def cmd_plan(args):
    """Batches: the non-forcing tables from the covers in .lake/std/cubes/tagT.txt; the forcing cubes
    (lean_qa's cubesA, from FData.lean) as they are; the listed supports (extra file)."""
    rows = []
    for table in ('M1', 'M2off', 'M2diag', 'S1off', 'S1diag'):
        f = os.path.join(OUT, 'cubes', 'tag%d.txt' % TAGFILE[table])
        cubes = [tuple(map(int, l.split())) for l in open(f) if l.strip()]
        B = BATCH[table]
        for s in range(0, len(cubes), B):
            write_batch(rows, table, cubes[s:s + B], 'cover of the %s records, cubes %d..%d of %d' % (table, s, min(len(cubes), s + B) - 1, len(cubes)))
    # forcing cubes of lean_qa's cubesA (FData.lean: idx, off, level, pos, neg)
    fd = open(os.path.join(L, 'Erdos811', 'QA', 'FData.lean')).read()
    cub = [tuple(int(x) if x.isdigit() else x for x in m) for m in re.findall(r'⟨(\d+), (true|false), (\d+), (\d+), (\d+)⟩', fd)]
    assert len(cub) == 355
    for table, off, lev in (('AFoffL1', 'true', 1), ('AFdiagL1', 'false', 1), ('AFdiagL2', 'false', 2)):
        sel = [(c[3], c[4]) for c in cub if c[1] == off and c[2] == lev]
        write_batch(rows, table, sel, 'the %d cubes of cubesA with off = %s, level %d' % (len(sel), off, lev))
    lf = os.path.join(OUT, 'listed_cubes.txt')
    if os.path.exists(lf):
        for table in ('S2diag', 'S2off'):
            sel = [tuple(map(int, l.split()[1:3])) for l in open(lf) if l.split()[0] == table]
            if sel:
                write_batch(rows, table, sel, 'standard images of the listed supports (%s)' % table)
    with open(TSV, 'w') as f:
        f.write('# idx table cubes md5(cube file) note (written by scripts/std_driver.py plan)\n')
        for r in rows:
            f.write('%d\t%s\t%d\t%s\t%s\n' % (r['idx'], r['table'], r['n'], r['md5'], r['note']))
    print(len(rows), 'batches')


def run(cmd, cwd=None, env=None, log=None):
    t0 = time.time()
    wrap = [sys.executable, os.path.join(L, 'scripts', 'timemem.py')] + cmd
    p = subprocess.run(wrap, cwd=cwd, env=env or ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = p.stdout
    m = re.search(r'TIMEMEM wall ([\d.]+) user ([\d.]+) sys ([\d.]+) maxrss_MB (\d+) exit (-?\d+)', out)
    if log:
        open(log, 'a').write(out)
    if not m:
        raise RuntimeError('command failed: %s\n%s' % (' '.join(cmd), out[-3000:]))
    return float(m.group(1)), float(m.group(2)) + float(m.group(3)), int(m.group(4)), int(m.group(5)), out


def check_fun(table):
    kind, rule, pool, _ = KINDS[table]
    w, cs = kind.split(':')
    c = cs.split(',')
    rl = 'true' if rule else 'false'
    if w == '3':
        return 'checkStd3 %s %s %s %s %s' % (c[0], c[1], c[2], rl, pool), 'batch3_of_check', 2
    return 'checkStd4 %s %s %s %s %s %s' % (c[0], c[1], c[2], c[3], rl, pool), 'batch4_of_check', 3


def lean_modules(b):
    i = b['idx']; t = b['table']
    kind, rule, pool, _ = KINDS[t]
    chk, lemma, d = check_fun(t)
    desc = ('Batch S%03d: %d cubes, table `%s` (standard cell %s, rule of record %s, pool `%s`, coverage\n'
            'depth %d); %s.  Cube file `lean/data/std/cubes/s%03d.txt` (md5 %s).'
            % (i, b['n'], t, kind, 'used' if rule else 'not used', pool, d, b['note'], i, b['md5']))
    chkmod = f'''/-
GENERATED by `lean/scripts/std_driver.py` (lane L-LEAN-STD) — do not edit.  The checker run for
batch S{i:03d} (no Mathlib: this module holds the only `native_decide` of the batch).

{desc}

The LRAT proof (compact encoding of `Erdos811/LratZ.lean`) is written to `lean/.lake/std/s{i:03d}.lratz`
by `lean/scripts/std_driver.py run {i}` and deleted after the build (its text is in the `.olean`).
-/
import Erdos811.Std.Check
import Erdos811.Std.Pools

namespace Erdos811.Cert.ClassA

open Erdos811.Std

/-- The {b['n']} cubes of batch S{i:03d} (masks of the cells required present and absent). -/
def cubes_s{i:03d} : List (Nat × Nat) := cubesOfText (include_str "../../../data/std/cubes/s{i:03d}.txt")

def lrat_s{i:03d} : String := include_str "../../../.lake/std/s{i:03d}.lratz"

theorem check_s{i:03d} : {chk} cubes_s{i:03d} lrat_s{i:03d} = true := by
  native_decide

end Erdos811.Cert.ClassA
'''
    thm = f'''/-
GENERATED by `lean/scripts/std_driver.py` (lane L-LEAN-STD) — do not edit.  The batch theorem of
batch S{i:03d} (paper Theorem 5.11).

{desc}
-/
import Erdos811.Std.Sound
import Erdos811.Cert.ClassA.S{i:03d}Check

namespace Erdos811.Cert.ClassA

/-- No pair of record of a rainbow-free, {d}-covering family of balanced words on a probability
space has a table matching one of the {b['n']} cubes of batch S{i:03d}. -/
theorem excludes_s{i:03d} : Census.CubeBatchExcludes {d} (Std.cubesOf cubes_s{i:03d}) :=
  Std.{lemma} check_s{i:03d}

end Erdos811.Cert.ClassA
'''
    os.makedirs(MODDIR, exist_ok=True)
    return [write_module(os.path.join(MODDIR, 'S%03dCheck.lean' % i), chkmod),
            write_module(os.path.join(MODDIR, 'S%03d.lean' % i), thm)]


def write_module(path, text):
    """As in cube_driver.py: 'same' if the file exists with this text; with E811_KEEP_MODULES=1 an
    existing file with another text is kept ('differs', regenerated text saved in .lake/std/)."""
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


def process(b):
    i = b['idx']; t = b['table']
    kind, rule, pool, poolfile = KINDS[t]
    name = 's%03d' % i
    log = os.path.join(OUT, 'log_%s.txt' % name)
    f = lambda e: os.path.join(OUT, name + e)
    rec = dict(idx=i, table=t, cubes=b['n'], kind=kind, rule=rule, pool=pool, cube_md5=b['md5'],
               start=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
    try:
        t0 = time.time()
        w, cpu, rss, ex, o = run(NICE + [os.path.join(L, '.lake', 'build', 'bin', 'stdengine'), 'dimacs', kind, str(rule),
                                 os.path.join(L, 'data', 'std', poolfile), os.path.join(CUBEDIR, name + '.txt'), f('.cnf')], log=log)
        assert ex == 0
        m = re.search(r'clauses (\d+) variables (\d+) failing_cuts (\d+) legal (\w+)', o)
        rec.update(emit_s=round(w, 1), clauses=int(m.group(1)), variables=int(m.group(2)),
                   failing_cuts=int(m.group(3)), legal=m.group(4))
        w, cpu, rss, ex, o = run(NICE + ['timeout', '3000', os.path.join(SOLV, 'cadical', 'build', 'cadical'), '-q',
                                 '--no-binary', f('.cnf'), f('.drat')], log=log)
        if 's UNSATISFIABLE' not in o:
            raise RuntimeError('cadical: not UNSAT')
        rec.update(cadical_s=round(w, 1), drat_bytes=os.path.getsize(f('.drat')))
        w, cpu, rss, ex, o = run(NICE + ['timeout', '3000', os.path.join(SOLV, 'drat-trim', 'drat-trim'), f('.cnf'), f('.drat'),
                                 '-L', f('.raw.lrat'), '-t', '3000'], log=log)
        if 's VERIFIED' not in o:
            raise RuntimeError('drat-trim: not VERIFIED')
        rec.update(drat_trim_s=round(w, 1), drat_trim_rss_MB=rss)
        os.remove(f('.drat'))
        ncl = rec['clauses']
        run(['python3', os.path.join(L, 'scripts', 'lrat_renumber.py'), str(ncl), f('.raw.lrat'), f('.lrat')], log=log)
        os.remove(f('.raw.lrat')); os.remove(f('.cnf'))
        run([os.path.join(L, '.lake', 'lratz'), f('.lrat'), f('.lratz')], log=log)
        rec.update(lrat_bytes=os.path.getsize(f('.lrat')), lratz_bytes=os.path.getsize(f('.lratz')))
        os.remove(f('.lrat'))
        rec['modules'] = lean_modules(b)
        mods = ['Erdos811.Cert.ClassA.S%03dCheck' % i, 'Erdos811.Cert.ClassA.S%03d' % i]
        w, cpu, rss, ex, o = run(['flock', LOCK] + NICE + ['timeout', '3600', 'lake', 'build'] + mods, cwd=L, log=log)
        if ex != 0:
            raise RuntimeError('lake build failed:\n' + o[-3000:])
        bm = re.findall(r'Built (Erdos811\.Cert\.ClassA\.S\d+(?:Check)?) \(([\d.]+)(m?s)\)', o)
        rec.update(build_wall=round(w, 1), build_cpu=round(cpu, 1), build_rss_MB=rss,
                   module_times={k: (float(v) / 1000 if u == 'ms' else float(v)) for k, v, u in bm})
        ol = os.path.join(L, '.lake', 'build', 'lib', 'lean', 'Erdos811', 'Cert', 'ClassA', 'S%03dCheck.olean' % i)
        rec['olean_bytes'] = os.path.getsize(ol)
        ir = os.path.join(L, '.lake', 'build', 'ir', 'Erdos811', 'Cert', 'ClassA')
        for fn in ('S%03dCheck.c' % i, 'S%03d.c' % i, 'S%03dCheck.setup.json' % i, 'S%03d.setup.json' % i):
            p = os.path.join(ir, fn)
            if os.path.exists(p):
                open(p, 'w').close()
        os.remove(f('.lratz'))
        rec.update(ok=True, total_wall=round(time.time() - t0, 1),
                   disk_free_GB=round(shutil.disk_usage(L).free / 2**30, 2))
    except Exception as e:
        rec.update(ok=False, error=str(e)[-2000:])
        for e2 in ('.cnf', '.drat', '.raw.lrat', '.lrat'):
            if os.path.exists(f(e2)):
                os.remove(f(e2))
    rec['end'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    os.makedirs(os.path.dirname(LOG), exist_ok=True)
    with open(LOG, 'a') as fh:
        fh.write(json.dumps(rec) + '\n')
    print('batch', i, t, 'ok' if rec.get('ok') else 'FAILED ' + rec.get('error', '')[:300], rec.get('total_wall'), flush=True)
    return rec


def done():
    """The batches whose latest record is ok (a later record `invalidated` cancels an earlier one)."""
    s = {}
    if os.path.exists(LOG):
        for l in open(LOG):
            r = json.loads(l)
            if r.get('ok'):
                s[r['idx']] = r
            elif r.get('invalidated'):
                s.pop(r['idx'], None)
    return s


def cmd_redo(args):
    reason = args[0]
    with open(LOG, 'a') as fh:
        for i in map(int, args[1:]):
            fh.write(json.dumps(dict(idx=i, ok=False, invalidated=reason,
                                     time=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))) + '\n')


STOP_FREE_GB = 4.0


def process_guarded(b):
    if shutil.disk_usage(L).free / 2**30 < STOP_FREE_GB or os.path.exists(os.path.join(OUT, 'STOP')):
        print('skipped batch', b['idx'], '(disk below %.1f GB or STOP file)' % STOP_FREE_GB, flush=True)
        return None
    return process(b)


def cmd_run(args):
    jobs = 1
    if args[:1] == ['-j']:
        jobs = int(args[1]); args = args[2:]
    os.makedirs(OUT, exist_ok=True)
    if not os.path.exists(os.path.join(L, '.lake', 'lratz')):
        subprocess.run(['gcc', '-O2', '-o', os.path.join(L, '.lake', 'lratz'), os.path.join(L, 'scripts', 'lratz.c')], check=True)
    B = batches(); dn = done()
    sel = [b for b in B if (not args or b['idx'] in map(int, args)) and b['idx'] not in dn]
    print('to do', len(sel), 'batches', flush=True)
    if jobs == 1:
        for b in sel:
            process_guarded(b)
    else:
        with Pool(jobs) as p:
            for _ in p.imap(process_guarded, sel):
                pass


if __name__ == '__main__':
    c = sys.argv[1]
    if c == 'plan':
        cmd_plan(sys.argv[2:])
    elif c == 'run':
        cmd_run(sys.argv[2:])
    elif c == 'redo':
        cmd_redo(sys.argv[2:])
    elif c == 'all':
        import std_all
        std_all.main(batches(), done())
