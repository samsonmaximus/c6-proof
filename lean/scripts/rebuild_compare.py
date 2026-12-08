#!/usr/bin/env python3
"""rebuild_compare.py [--manifest OUT.txt]   (lane L-REBUILD)

After `scripts/rebuild_from_clone.sh`: compares what the rebuild generated with the records that the
lanes left in git when the proof was first built (29 Nov 2026).  Nothing here is needed for the
proof (Lean checks every file it reads); it answers "did the pipeline reproduce the same files?".

  census  md5 of .lake/census/phi_gen.cnf and phi_gen.r.lrat (lean/README.md)
  rd, cov md5 of every .lake/rd/*.lrat, .lake/cov/*.lrat against prover/lanes/LLEANRD/lrat_md5.json,
          prover/lanes/LLEANCOV/lrat_md5.json
  qr      md5 of the pruned files and proofs in .lake/qr against prover/lanes/LLEANQR/qr_files_md5.json
  cubes   per batch: sizes of the CNF, DRAT, LRAT, certificate and .olean of the rebuild
          (.lake/rebuild/cube_batches.jsonl) against prover/lanes/LLEANG/batches.jsonl; the md5 of each
          exported certificate was already compared by the driver with LQC/results_cert.jsonl
  std     per batch, likewise (.lake/rebuild/std_batches.jsonl against prover/lanes/LLEANSTD/batches.jsonl)

  --manifest OUT.txt   also write the md5 of every generated proof file still on disk
                       (m1, m2, census, avg, rd, cov, qr, std/stars), sorted by path
"""
import os, sys, json, hashlib, glob

L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.path.dirname(L)
LANES = os.path.join(REPO, 'prover', 'lanes')
R = os.path.join(L, '.lake', 'rebuild')


def md5(p):
    h = hashlib.md5()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def cmp_md5(name, d, rec):
    same = diff = missing = 0; bad = []
    for f, m in sorted(rec.items()):
        p = os.path.join(L, '.lake', d, f)
        if not os.path.exists(p):
            missing += 1
        elif md5(p) == m:
            same += 1
        else:
            diff += 1; bad.append(f)
    print('%-7s %d files of record: %d identical (md5), %d different, %d not on disk' % (name, len(rec), same, diff, missing))
    for f in bad[:20]:
        print('          different:', f)
    return diff


def latest_ok(path):
    ok = {}
    if os.path.exists(path):
        for l in open(path):
            r = json.loads(l)
            if r.get('ok'):
                ok[r['idx']] = r
            elif r.get('invalidated'):
                ok.pop(r['idx'], None)
    return ok


def cmp_batches(name, new, old, keys):
    a, b = latest_ok(new), latest_ok(old)
    same = 0; bad = []
    for i in sorted(b):
        if i not in a:
            continue
        d = [k for k in keys if a[i].get(k) != b[i].get(k)]
        if d:
            bad.append((i, d))
        else:
            same += 1
    mods = sum('differs' in r.get('modules', []) for r in a.values())
    print('%-7s %d batches rebuilt of %d of record: %d with identical %s; %d different; modules differing from git: %d'
          % (name, len(a), len(b), same, '/'.join(keys), len(bad), mods))
    for i, d in bad[:20]:
        print('          batch %d: %s' % (i, ', '.join('%s %s -> %s' % (k, b[i].get(k), a[i].get(k)) for k in d)))
    return len(bad)


if __name__ == '__main__':
    c = os.path.join(L, '.lake', 'census')
    for f, m in (('phi_gen.cnf', '39591a6ce9140b133c5178f5c659f9db'), ('phi_gen.r.lrat', '6217c72b4d08743e5a140355b124770b')):
        p = os.path.join(c, f)
        print('census  %s: %s' % (f, 'not on disk' if not os.path.exists(p) else 'identical (md5)' if md5(p) == m else 'DIFFERENT ' + md5(p)))
    cmp_md5('rd', 'rd', json.load(open(os.path.join(LANES, 'LLEANRD', 'lrat_md5.json'))))
    cmp_md5('cov', 'cov', json.load(open(os.path.join(LANES, 'LLEANCOV', 'lrat_md5.json'))))
    cmp_md5('qr', 'qr', json.load(open(os.path.join(LANES, 'LLEANQR', 'qr_files_md5.json'))))
    cmp_batches('cubes', os.path.join(R, 'cube_batches.jsonl'), os.path.join(LANES, 'LLEANG', 'batches.jsonl'),
                ['clauses', 'drat_bytes', 'lrat_bytes', 'lratz_bytes', 'json_bytes', 'cubes', 'base_cuts', 'descriptors', 'olean_bytes'])
    cmp_batches('std', os.path.join(R, 'std_batches.jsonl'), os.path.join(LANES, 'LLEANSTD', 'batches.jsonl'),
                ['clauses', 'variables', 'failing_cuts', 'drat_bytes', 'lrat_bytes', 'lratz_bytes', 'olean_bytes'])
    if '--manifest' in sys.argv:
        out = sys.argv[sys.argv.index('--manifest') + 1]
        n = 0
        with open(out, 'w') as f:
            for d in ('m1', 'm2', 'census', 'avg', 'rd', 'cov', 'qr', 'std/stars'):
                for p in sorted(glob.glob(os.path.join(L, '.lake', d, '*'))):
                    if p.endswith(('.lrat', '.lratz', '.json')) and os.path.isfile(p):
                        f.write('%s  .lake/%s/%s\n' % (md5(p), d, os.path.basename(p))); n += 1
        print('manifest:', n, 'files ->', out)
