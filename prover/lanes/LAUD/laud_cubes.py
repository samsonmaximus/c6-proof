#!/usr/bin/env python3
"""laud_cubes.py (L-AUD): the cube table of the snapshot.   python3 laud_cubes.py SNAPDIR OUTDIR
For every cube of every cubes_<tag>.jsonl of the snapshot: the certification records (results_cert.jsonl) that contain it,
and its referee status, decided by the referee's own record files:
  R34  the cube lies in a lane batch (tag, first, last) with certified = true whose CNF md5 equals the md5 of a record of
       REF_34/ver/results_ref34.jsonl with s UNSATISFIABLE and s VERIFIED;
  R38  the same with REF_38/ver/results_ref38.jsonl;
  CERT in a batch with certified = true, no referee record;
  NONE in no batch with certified = true.
Checks: cube ids sequential; pos & neg = 0; the cube matches the mask it was learnt on; clause-count checksum of every certified
batch (header variables - base variables = number of cubes; file clauses = base + cut clauses + 1 + cube literals); the referee's
own copies of the cube files agree with the snapshot on every refereed batch.
Writes OUTDIR/cubes.txt (gid pos neg), OUTDIR/cube_table.json."""
import sys, os, json, glob, collections
snap, out = sys.argv[1], sys.argv[2]
LANES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
NV = {None: 49536, 'L1': 49536, 'RG': 130716, 'RGL': 736596, 'S': 383166}
recs = [json.loads(l) for l in open(snap + '/results_cert.jsonl')]
ref = {}
for name, path in (('R34', snap + '/named/REF/results_ref34.jsonl'), ('R38', snap + '/named/REF/results_ref38.jsonl')):
    for l in open(path):
        r = json.loads(l)
        ok = r.get('result') == 's UNSATISFIABLE' and r.get('check') == 's VERIFIED' and r.get('certified') and r.get('header_ok')
        ref.setdefault((r['tag'], r['first_cube'], r['last_cube']), []).append((name, r['md5'], bool(ok), r))
cubes = {}
for f in sorted(glob.glob(snap + '/cubes_*.jsonl')):
    t = os.path.basename(f)[6:-6]; L = [json.loads(l) for l in open(f)]
    assert [c['cube'] for c in L] == list(range(len(L))), 'cube ids not sequential in ' + f
    for c in L:
        assert c['pos'] & c['neg'] == 0 and c['pos'] & ~c['mask'] == 0 and c['neg'] & c['mask'] == 0, (f, c['cube'])
    cubes[t] = L
problems = []; batches = []
for i, r in enumerate(recs):
    t, a, b = r['tag'], r['first_cube'], r['last_cube']
    rr = dict(rec=i, tag=t, first=a, last=b, certified=bool(r.get('certified')), design=r.get('design') or 'L1', md5=r['md5'], referee=None, checks=[])
    L = cubes.get(t, [])[a:b + 1]
    if r.get('certified'):
        if not (r['result'] == 's UNSATISFIABLE' and r.get('check') == 's VERIFIED' and r['header_ok']): problems.append('record %d certified without UNSAT/VERIFIED/header_ok' % i)
        nlit = sum(bin(c['pos']).count('1') + bin(c['neg']).count('1') for c in L)
        hv, hc = map(int, r['header'].split()[2:])
        if len(L) != b - a + 1 or r['cubes'] != len(L): problems.append('record %d (%s %d..%d): cube count %d vs file %d' % (i, t, a, b, r['cubes'], len(L)))
        if hv - NV[r.get('design')] != len(L): problems.append('record %d (%s %d..%d): header variables give %d cubes, file %d' % (i, t, a, b, hv - NV[r.get('design')], len(L)))
        if r['file_clauses'] != r['base_clauses'] + r['distinct_cut_clauses'] + 1 + nlit: problems.append('record %d (%s %d..%d): clause checksum: file %d, base+cuts+1+literals of the snapshot cubes %d' % (i, t, a, b, r['file_clauses'], r['base_clauses'] + r['distinct_cut_clauses'] + 1 + nlit))
        if any(c['nlog'] > r['nlog'] for c in L): problems.append('record %d (%s %d..%d): a cube needs a longer clause log than the certificate has' % (i, t, a, b))
        for name, md5, ok, q in ref.get((t, a, b), []):
            if md5 == r['md5'] and ok:
                rr['referee'] = name
                if q.get('cube_literals') is not None and q['cube_literals'] != nlit: problems.append('record %d: referee %s cube literals %d, snapshot %d' % (i, name, q['cube_literals'], nlit))
                if q['cubes'] != len(L): problems.append('record %d: referee %s cube count differs' % (i, name))
            elif md5 != r['md5']: problems.append('record %d (%s %d..%d): referee %s record with another md5' % (i, t, a, b, name))
    batches.append(rr)
# referee copies of the cube files
refcopy = {'R34': [LANES + '/REF_34/snap'], 'R38': [LANES + '/REF_38/pools', LANES + '/REF_38/snap']}
ncmp = collections.Counter()
for rr in batches:
    if not rr['referee']: continue
    t, a, b = rr['tag'], rr['first'], rr['last']; found = False
    for d in refcopy[rr['referee']]:
        p = '%s/cubes_%s.jsonl' % (d, t)
        if not os.path.exists(p): continue
        L = [json.loads(l) for l in open(p)]; found = True
        mine = [(c['cube'], c['pos'], c['neg']) for c in cubes[t][a:b + 1]]; theirs = [(c['cube'], c['pos'], c['neg']) for c in L[a:b + 1]]
        if mine == theirs: ncmp[rr['referee'] + ' equal'] += 1
        else: ncmp[rr['referee'] + ' DIFFERENT'] += 1; problems.append('batch %s %d..%d: cubes of the referee copy %s differ from the snapshot' % (t, a, b, p))
    if not found: ncmp[rr['referee'] + ' no copy'] += 1; problems.append('batch %s %d..%d: no referee copy of the cube file found' % (t, a, b))
RANK = {'R34': 0, 'R38': 1, 'CERT': 2, 'NONE': 3}
table = []; gid = 0
with open(out + '/cubes.txt', 'w') as f:
    for t in sorted(cubes):
        for c in cubes[t]:
            bs = [rr for rr in batches if rr['tag'] == t and rr['first'] <= c['cube'] <= rr['last'] and rr['certified']]
            st = min([rr['referee'] or 'CERT' for rr in bs] or ['NONE'], key=RANK.get)
            refs = sorted({rr['referee'] for rr in bs if rr['referee']})
            table.append(dict(gid=gid, tag=t, cube=c['cube'], pos=c['pos'], neg=c['neg'], cls=c['cls'], status=st, referees=refs, batches=['%s %d..%d' % (t, rr['first'], rr['last']) for rr in bs],
                              design=(bs[0]['design'] if bs else None)))
            f.write('%d %d %d\n' % (gid, c['pos'], c['neg'])); gid += 1
json.dump(dict(batches=batches, cubes=table, problems=problems, referee_copy_comparison=dict(ncmp)), open(out + '/cube_table.json', 'w'))
cs = collections.Counter(c['status'] for c in table); bsn = collections.Counter((b['certified'], b['referee']) for b in batches)
print('cubes', len(table), dict(cs)); print('batch records', len(batches), {str(k): v for k, v in bsn.items()}); print('referee copies', dict(ncmp))
print('distinct cubes (pos, neg):', len({(c['pos'], c['neg']) for c in table}))
print('problems:', len(problems))
for p in problems: print('  ', p)
