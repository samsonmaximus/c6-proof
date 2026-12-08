#!/usr/bin/env python3
"""fam_tables.py: summary tables of fam_full.jsonl and fam_sets.jsonl (markdown)."""
import json, re, collections
print('### FULL question (m further words, covering)\n\n| N | table (c; leaves) | m | variant | verdict | solve s | header | CNF md5 | DRAT |\n|---|---|---|---|---|---|---|---|---|')
for l in open('fam_full.jsonl'):
    r = json.loads(l); print('| %d | %d; %s | %d | %s | %s | %s | %s | %s | %s |' % (r['N'], r['centre'], ','.join(map(str, r['leaves'])), r['m'], r['variant'], r['result'], r['solve_sec'], r.get('header', ''), r.get('cnf_md5', ''), r.get('check', '')))
R = {}
for l in open('fam_sets.jsonl'):
    r = json.loads(l)
    if r['result'] in ('SAT', 'UNSAT'): R[(r['centre'], tuple(r['leaves']), r['stages'])] = r
print('\n### Demand sets, one role word per demand, variant F\n\n| N | table (c; leaves) | demand set | role words | verdict | solve s | header | CNF md5 | DRAT / brute force |\n|---|---|---|---|---|---|---|---|---|')
for (c, lv, st), r in sorted(R.items(), key=lambda kv: (kv[1]['N'], kv[0])):
    print('| %d | %d; %s | %s | %d | %s | %s | %s | %s | %s |' % (r['N'], c, ','.join(map(str, lv)), st.replace('*', '×'), r['words'], r['result'], r['solve_sec'], r.get('header') or '', r.get('cnf_md5') or '', r.get('check') or ('words checked: %s' % r.get('bf'))))
# cap table: sets of the form C*,P*r5,A<g>*r1
print('\n### Row pairs (r5, r1): centre rows complete, r5 complete rows of A_5, r1 complete rows of A_g\n\n| table (c; leaves) | lambda | g | n_g | min other leaf | n_g + min | SAT at | UNSAT at |\n|---|---|---|---|---|---|---|---|')
G = collections.defaultdict(lambda: dict(SAT=[], UNSAT=[]))
for (c, lv, st), r in R.items():
    m = re.fullmatch(r'C\*,P\*(\d+),A(\d)\*(\d+)', st)
    if m: G[(c, lv, int(m.group(2)))][r['result']].append((int(m.group(1)), int(m.group(3))))
bad = 0; pts = 0
for (c, lv, g), d in sorted(G.items()):
    ng = lv[g - 1]; mo = min(lv[i] for i in range(4) if i != g - 1); cap = ng + mo
    for (a, b) in d['SAT']: pts += c == 1; bad += (c == 1 and a + b > cap)
    for (a, b) in d['UNSAT']: pts += c == 1; bad += (c == 1 and a + b <= cap)
    print('| %d; %s | %d | %d | %d | %d | %d | %s | %s |' % (c, ','.join(map(str, lv)), c + sum(lv), g, ng, mo, cap, ' '.join('(%d,%d)' % p for p in sorted(d['SAT'])), ' '.join('(%d,%d)' % p for p in sorted(d['UNSAT']))))
print('\ncentre-1 points: %d, of which contradict "UNSAT iff r5 + r1 > n_g + min": %d' % (pts, bad))
