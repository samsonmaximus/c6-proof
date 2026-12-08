#!/usr/bin/env python3
"""summ.py (L-QC): tables for the report from the cover runs.   python3 summ.py TAG [TAG ...]
Merged status over the runs (a class is covered if some run has it inside a cube), counts by shape and forcing flag, rate series
(CPU seconds of the engine process, supports processed, cubes, classes covered), cube sizes; writes
residue_depth1_feasible.json (classes with a FEASIBLE verdict and not covered), residue_unknown.json, residue_open.bin
(uint64 masks of the classes never processed and not covered)."""
import sys, json, collections, statistics as st, numpy as np
import lookup
tags = sys.argv[1:]; M, idx, sh, fo = lookup.load(); S = lookup.merged_status(tags); names = ['6', '51', '42', '411', '222']
print('merged status over runs', tags)
print('shape forcing | classes | covered by cubes | FEASIBLE at depth 1 | UNKNOWN (cap) | not processed')
for s in range(5):
    for f in (0, 1):
        m = (sh == s) & (fo == bool(f))
        if m.sum(): print('%4s %d | %7d | %7d | %5d | %5d | %7d' % (names[s], f, m.sum(), (S[m] > 0).sum(), (S[m] == -1).sum(), (S[m] == -2).sum(), (S[m] == 0).sum()))
print(' all   | %7d | %7d | %5d | %5d | %7d' % (len(S), (S > 0).sum(), (S == -1).sum(), (S == -2).sum(), (S == 0).sum()))
for t in tags:
    R = {}
    for l in open('results_cover_%s.jsonl' % t):
        r = json.loads(l); R[r['cls']] = r
    R = list(R.values()); offc = 0.0; prev = 0.0          # 'cpu' restarts at 0 when a run is resumed: make it cumulative (file order)
    for r in R:
        if 'cpu' in r:
            if r['cpu'] < prev: offc += prev
            prev = r['cpu']; r['cpu'] = round(r['cpu'] + offc, 1)
    K = [r for r in R if r['verdict'] == 'KILLED']
    print('\nrun', t, ': supports processed', len(R), dict(collections.Counter(r['verdict'] for r in R)), 'engine CPU sec (sum over supports)', round(sum(r['sec'] for r in R)), 'process CPU', R[-1].get('cpu'), 'pool', R[-1]['pool'], 'clauses', R[-1]['log'])
    if K:
        print('  cube literals (off-diagonal cells fixed, of 30): min %d median %d max %d' % (min(r['lits'] for r in K), st.median(r['lits'] for r in K), max(r['lits'] for r in K)))
        print('  classes matched per cube: median %d mean %.0f max %d;  newly covered per cube: mean %.1f' % (st.median(r['classes_matched'] for r in K if r.get('classes_matched') is not None), st.mean(r['classes_matched'] for r in K if r.get('classes_matched') is not None), max(r['classes_matched'] for r in K if r.get('classes_matched') is not None), st.mean(r['classes_new'] for r in K)))
        print('  CPU sec per support: KILLED median %.2f mean %.2f;  others mean %.2f' % (st.median(r['sec'] for r in K), st.mean(r['sec'] for r in K), st.mean([r['sec'] for r in R if r['verdict'] != 'KILLED'] or [0])))
    if 'cpu' in R[-1]:
        print('  series: process CPU sec | supports | cubes | classes covered (this run) | FEASIBLE | UNKNOWN')
        marks = [100, 300, 600, 1200, 1800, 2700, 3600, 5400, 7200, 9000, 10800, 12600, 14400, 18000, 21600, 28800]; j = 0; nf = nu = nk = 0
        for i, r in enumerate(R):
            nf += r['verdict'] == 'FEASIBLE'; nu += r['verdict'] == 'UNKNOWN'; nk += r['verdict'] == 'KILLED'
            while j < len(marks) and (i + 1 == len(R) or R[i + 1]['cpu'] > marks[j]):
                if r['cpu'] <= marks[j] or i + 1 == len(R): print('   %6d | %5d | %5d | %7d | %4d | %4d' % (min(marks[j], r['cpu']) if i + 1 < len(R) else r['cpu'], i + 1, nk, r['covered'], nf, nu))
                j += 1
                if i + 1 == len(R): break
json.dump([dict(cls=int(i), mask=int(M[i]), shape=names[sh[i]], forcing=bool(fo[i]), cells=bin(int(M[i])).count('1')) for i in np.nonzero(S == -1)[0]], open('residue_depth1_feasible.json', 'w'))
json.dump([dict(cls=int(i), mask=int(M[i]), shape=names[sh[i]], forcing=bool(fo[i]), cells=bin(int(M[i])).count('1')) for i in np.nonzero(S == -2)[0]], open('residue_unknown.json', 'w'))
M[S == 0].tofile('residue_open.bin')
print('\nwritten: residue_depth1_feasible.json (%d), residue_unknown.json (%d), residue_open.bin (%d masks)' % ((S == -1).sum(), (S == -2).sum(), (S == 0).sum()))
