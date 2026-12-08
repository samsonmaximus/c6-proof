#!/usr/bin/env python3
"""depth2_table.py (L-QC, round 2): the depth-2 numbers of record for the depth-1 residue.
  python3 depth2_table.py            (reads residue_depth1_feasible.json, cubes_rg.jsonl, cubes_rgl.jsonl, results_cert.jsonl,
                                      results_cover_rg.jsonl, results_cover_rgl.jsonl, results_rg7probe.jsonl)
A class counts as "Certified killed at depth 2" only if one of its members matches a cube that lies in a batch with a
`certified: true` record (recount by covercheck, independent C code).  Cubes learnt but not yet certified are listed separately.
Writes residue_depth2.json (one row per class of the depth-1 residue with its depth-2 status) and prints the tables."""
import json, subprocess, collections, os
import numpy as np
import lookup
M, idx, sh, fo = lookup.load(); names = ['6', '51', '42', '411', '222']
R = json.load(open('residue_depth1_feasible.json')); ids = [e['cls'] for e in R]
cert = collections.defaultdict(list)
for l in open('results_cert.jsonl'):
    r = json.loads(l)
    if r.get('certified'): cert[r['tag']].append((r['first_cube'], r['last_cube']))
def covered(tag, only_certified):
    if not os.path.exists('cubes_%s.jsonl' % tag): return np.zeros(len(M), dtype=bool), 0
    cubes = [json.loads(l) for l in open('cubes_%s.jsonl' % tag)]
    if only_certified: cubes = [c for c in cubes if any(a <= c['cube'] <= b for a, b in cert[tag])]
    if not cubes: return np.zeros(len(M), dtype=bool), 0
    f = 'cubes_d2_%s_%d.txt' % (tag, only_certified); open(f, 'w').write(''.join('%d %d\n' % (c['pos'], c['neg']) for c in cubes))
    subprocess.run(['./covercheck', 'classb_all.bin', f, f + '.bin'], capture_output=True, text=True); cov = np.fromfile(f + '.bin', dtype=np.uint8).astype(bool); os.remove(f); os.remove(f + '.bin')
    return cov, len(cubes)
TAGS = ('rgtest', 'rg', 'rgl', 's', 's6', 's7'); DES = dict(rgtest='RG', rg='RG', rgl='RGL', s='S', s6='S', s7='S')
NREC_S6 = sum(1 for _ in open('results_cover_s6.jsonl'))      # run s7 (engine with the trigger fix) starts as a copy of run s6
cv = {}
for tag in TAGS:
    for oc in (1, 0): cv[(tag, oc)] = covered(tag, oc)
print('cubes: ' + '; '.join('%s %d certified of %d learnt' % (t, cv[(t, 1)][1], cv[(t, 0)][1]) for t in TAGS))
last = {}
for tag in TAGS:
    if os.path.exists('results_cover_%s.jsonl' % tag):
        for l in open('results_cover_%s.jsonl' % tag):
            r = json.loads(l); last[(tag, r['cls'])] = r
new7 = {json.loads(l)['cls'] for l in list(open('results_cover_s7.jsonl'))[NREC_S6:]} if os.path.exists('results_cover_s7.jsonl') else set()
probe = {}
if os.path.exists('results_rg7probe.jsonl'):
    for l in open('results_rg7probe.jsonl'): r = json.loads(l); probe[r['mask']] = r
rows = []; tab = collections.Counter(); per = collections.Counter()
for e in R:
    c = e['cls']; row = dict(e); st = None
    for d in ('RG', 'RGL', 'S'):
        ts = [t for t in TAGS if DES[t] == d]
        if any(cv[(t, 1)][0][c] for t in ts): v = 'Certified killed'
        elif any(cv[(t, 0)][0][c] for t in ts): v = 'killed, cube not certified'
        else:
            vs = [(t, last[(t, c)]['verdict']) for t in ts if (t, c) in last and not (t == 's7' and c not in new7)]; v = vs[-1][1] if vs else 'not run'
            if d == 'S' and v == 'FEASIBLE' and vs[-1][0] != 's7': v = 'FEASIBLE before the trigger fix (withdrawn)'
        row['design_' + d] = v; per[(d, v)] += 1
        if st is None and v == 'Certified killed': st = 'Certified killed at depth 2 (first by design %s)' % d
    p = probe.get(e['mask']); row['words_at_RG_level'] = bool(p and p['verdict'] == 'REALISED'); row['words_file'] = p.get('path') if p else None
    if st is None:
        vs = [row['design_' + d] for d in ('RG', 'RGL', 'S')]
        if all(v == 'not run' for v in vs): st = 'not processed at depth 2'
        elif any(v.startswith('killed') for v in vs): st = 'killed by a cube that is not certified'
        elif row['words_at_RG_level']: st = 'resists; explicit words at RG level exist (design RG fails)'
        else: st = 'resists the designs run on it (engine verdicts FEASIBLE / UNKNOWN)'
    row['depth2'] = st; rows.append(row); tab[((e['shape'], e['vc'], e['forcing']), st)] += 1
json.dump(rows, open('residue_depth2.json', 'w'), indent=0)
sts = sorted({k[1] for k in tab}); grp = sorted({k[0] for k in tab})
print('\ndepth-1 residue: %d classes' % len(R))
for s_ in sts: print('  %-70s %4d' % (s_, sum(n for k, n in tab.items() if k[1] == s_)))
print('\nper design (classes of the residue): ' + '; '.join('%s %s %d' % (d, v, n) for (d, v), n in sorted(per.items())))
print('\n(shape, vertex cover number, forcing) | ' + ' | '.join(sts))
for g in grp: print('  %s | ' % (g,) + ' | '.join(str(tab.get((g, s_), 0)) for s_ in sts))
