#!/usr/bin/env python3
"""final_count.py (L-QC): the numbers of record.   python3 final_count.py TAG [TAG ...]
1. Cubes of record = the cubes of the runs that lie in a batch with a `certified: true` record in results_cert.jsonl.
2. The classes covered by these cubes are recounted by covercheck (independent C code, own group images).
3. Cross-table with the engine verdicts (FEASIBLE / UNKNOWN / not processed) and with the vertex cover number of the
   off-diagonal graph.  Writes cubes_certified.txt (pos neg per line), covered_certified.bin (one byte per class) and the residue files:
   residue_depth1_feasible.json, residue_unknown.json, residue_open.bin (uint64 masks; classes neither covered by a certified cube nor
   decided FEASIBLE / UNKNOWN)."""
import sys, json, subprocess, collections, numpy as np
import lookup, vc
tags = sys.argv[1:]; cert = collections.defaultdict(list)
for l in open('results_cert.jsonl'):
    r = json.loads(l)
    if r.get('certified'): cert[r['tag']].append((r['first_cube'], r['last_cube'], r['md5'], r['header']))
ncub = ncert = 0
with open('cubes_certified.txt', 'w') as f:
    for t in tags:
        for l in open('cubes_%s.jsonl' % t):
            c = json.loads(l); ncub += 1
            if any(a <= c['cube'] <= b for a, b, _, _ in cert[t]): f.write('%d %d\n' % (c['pos'], c['neg'])); ncert += 1
print('cubes learnt', ncub, '; in certified batches', ncert, '; certified batches', sum(len(set(v)) for v in cert.values()))
print(subprocess.run(['./covercheck', 'classb_all.bin', 'cubes_certified.txt', 'covered_certified.bin'], capture_output=True, text=True).stdout)
M, idx, sh, fo = lookup.load(); cov = np.fromfile('covered_certified.bin', dtype=np.uint8).astype(bool); st = lookup.merged_status(tags); V = vc.vc_all(M); names = ['6', '51', '42', '411', '222']
print('driver bookkeeping: covered', int((st > 0).sum()), '; covered by certified cubes (recount)', int(cov.sum()), '; in driver but not certified', int(((st > 0) & ~cov).sum()), '; certified but not in driver', int((cov & ~(st > 0)).sum()))
# consistency: a support with a feasible depth-1 LP satisfies every valid cut clause, so no class with a FEASIBLE verdict (in any
# run) may be matched by a certified cube
feas_any = np.zeros(len(M), dtype=bool)
for t in tags: feas_any |= np.load('state_%s/status.npy' % t) == -1
print('classes with a FEASIBLE verdict in some run:', int(feas_any.sum()), '; of these matched by a certified cube (must be 0):', int((feas_any & cov).sum()), '; marked covered by the driver in another run (must be 0):', int((feas_any & (st > 0)).sum()))
final = np.where(cov, 1, np.where(st > 0, 0, st))        # 1 certified-covered, -1 FEASIBLE, -2 UNKNOWN, 0 open
print('\nshape forcing | classes | Certified killed | FEASIBLE at depth 1 | UNKNOWN | open')
for s in range(5):
    for f in (0, 1):
        m = (sh == s) & (fo == bool(f))
        if m.sum(): print('%4s %d | %7d | %7d | %5d | %4d | %6d' % (names[s], f, m.sum(), (final[m] == 1).sum(), (final[m] == -1).sum(), (final[m] == -2).sum(), (final[m] == 0).sum()))
print(' all   | %7d | %7d | %5d | %4d | %6d' % (len(M), (final == 1).sum(), (final == -1).sum(), (final == -2).sum(), (final == 0).sum()))
print('\nvertex cover number of the off-diagonal graph | classes | Certified killed | FEASIBLE | UNKNOWN | open')
for k in range(1, 6):
    m = V == k
    print('  %d | %7d | %7d | %5d | %4d | %6d' % (k, m.sum(), (final[m] == 1).sum(), (final[m] == -1).sum(), (final[m] == -2).sum(), (final[m] == 0).sum()))
print('\nFEASIBLE at depth 1 by shape, vertex cover number, forcing:', sorted(collections.Counter((names[sh[i]], int(V[i]), bool(fo[i])) for i in np.nonzero(final == -1)[0]).items()))
row = lambda i: dict(cls=int(i), mask=int(M[i]), shape=names[sh[i]], forcing=bool(fo[i]), cells=bin(int(M[i])).count('1'), vc=int(V[i]))
json.dump([row(i) for i in np.nonzero(final == -1)[0]], open('residue_depth1_feasible.json', 'w')); json.dump([row(i) for i in np.nonzero(final == -2)[0]], open('residue_unknown.json', 'w'))
M[final == 0].tofile('residue_open.bin'); np.save('final_status.npy', final.astype(np.int8))
print('written: cubes_certified.txt, covered_certified.bin, final_status.npy, residue_depth1_feasible.json (%d), residue_unknown.json (%d), residue_open.bin (%d)' % ((final == -1).sum(), (final == -2).sum(), (final == 0).sum()))
