#!/usr/bin/env python3
"""summarize.py : totals and maxima of lean/data/pp/measure.jsonl (written by make_cert.sh)."""
import json, re, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
R = {}
for l in open(os.path.join(HERE, '..', '..', 'data', 'pp', 'measure.jsonl')):
    r = json.loads(l)
    R[r['rec']] = r
def tm(s):
    m = re.search(r'wall ([\d.]+) user ([\d.]+) sys ([\d.]+) maxrss_MB (\d+)', s)
    return (float(m.group(1)), float(m.group(2)) + float(m.group(3)), int(m.group(4))) if m else (0, 0, 0)
rows = []
for k in sorted(R):
    r = R[k]
    if r.get('error'):
        print('ERROR record', k); continue
    e, c, d, k2 = tm(r['emit']), tm(r['cadical']), tm(r['drat_trim']), tm(r['core'])
    core = int(re.search(r'core (\d+)', r['core']).group(1)); add = int(re.search(r'added (\d+)', r['core']).group(1))
    unsat = 'UNSATISFIABLE' in r['cadical']
    rows.append((k, r['clauses'], e, c, d, k2, r['full_lrat_bytes'], core, add, r['desc_bytes'], r['lrat_bytes'], unsat))
print('records', len(rows), 'all UNSAT' if all(x[-1] for x in rows) else 'NOT ALL UNSAT')
print('clauses total %d, max %d, min %d' % (sum(x[1] for x in rows), max(x[1] for x in rows), min(x[1] for x in rows)))
for name, idx in [('emit', 2), ('cadical', 3), ('drat-trim -L', 4), ('core extraction', 5)]:
    print('%-16s CPU total %.0f s, max wall %.1f s, max memory %d MB' % (name, sum(x[idx][1] for x in rows), max(x[idx][0] for x in rows), max(x[idx][2] for x in rows)))
print('full LRAT (transient): total %.2f GB, max %.0f MB' % (sum(x[6] for x in rows) / 1e9, max(x[6] for x in rows) / 1e6))
print('core originals: total %d, max %d; added lemmas: total %d, max %d' % (sum(x[7] for x in rows), max(x[7] for x in rows), sum(x[8] for x in rows), max(x[8] for x in rows)))
print('stored (.desc + core .lrat): total %.1f MB, max %.0f KB' % (sum(x[9] + x[10] for x in rows) / 1e6, max(x[9] + x[10] for x in rows) / 1e3))
