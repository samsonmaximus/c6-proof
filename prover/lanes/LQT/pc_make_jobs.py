#!/usr/bin/env python3
"""pc_make_jobs.py: build pc_jobs/LQT_resist_pc/jobs.jsonl from the records of this machine (nscheme2.jsonl, ns_reg_closed.json, ns_m.jsonl).  Order = priority; the list can be cut anywhere.
   A  C1 instances with T^ac left UNKNOWN at the caps here (hypothesis-free and regions of the cover; G: on m-intervals), cap 3600 s;
   B  full-mode scans (off-diagonal cells, all r) of the regions of the cover by the two largest active diagonal cells that are still open, 600 s per instance, cap 7200 s;
   C  for the same open regions: the C1 instances that are FEASIBLE with T^ac, rerun with the larger trees ac+hand (cap 3600 s) -- the 4 instances per region whose T^ac run needed most cuts;
   D  full-mode scans of the low m-intervals of the block classes whose upper m-range is closed, cap 7200 s;
   E  hypothesis-free: the 3 hardest T^ac-feasible instances per class with ac+hand (cap 3600 s) and the hardest one with all 30 conditional words (cap 7200 s)."""
import json, os, collections, sys
import dq, ns_m
HERE = os.path.dirname(os.path.abspath(__file__)); JOB = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'pc_jobs', 'LQT_resist_pc'))
T = {('c%d' % t['cls']): t for t in json.load(open('targets.json'))}; RC = json.load(open('ns_reg_closed.json')); closed = {r['cls'] for r in json.load(open('ns_closures.json'))} | {int(n[1:]) for n in RC['closed']} | {10}
OPEN = [n for n in T if int(n[1:]) not in closed]; R = [json.loads(l) for l in open('nscheme2.jsonl')]; jobs = []; seen = set()
last = collections.OrderedDict()                              # final verdict per instance (a decided verdict is never replaced by UNKNOWN)
for r in R:
    if r.get('summary') or r['name'] not in OPEN: continue
    k = (r['name'], tuple(r['hyps']), tuple(r['Z']), r['a'], json.dumps(r['conds']), r['tree']); o = last.get(k)
    if o is None or r['C1'] != 'UNKNOWN' or o['C1'] == 'UNKNOWN': last[k] = r
regclosed = collections.defaultdict(set)                      # regions (by hypothesis set) already closed
for r in R:
    if r.get('summary') and r['closing']: regclosed[r['name']].add(tuple(r['hyps']))
def c1job(r, tree, cap, tag):
    key = (r['name'], tuple(r['hyps']), tuple(r['Z']), r['a'], json.dumps(r['conds']), tree)
    if key in seen or tuple(r['hyps']) in regclosed[r['name']]: return
    seen.add(key); jobs.append(dict(id='%s%04d' % (tag, len(jobs)), kind='C1', cls=int(r['name'][1:]), rows=r['S'], region=r['region'], hyps=r['hyps'], Z=r['Z'], a=r['a'], conds=r['conds'], tree=tree, cap=cap, c2=r['c2']))
def point(reg):                                              # single values of m (probes) are not part of a cover
    if not reg.startswith('free_m'): return False
    a, b = reg[6:-1].split('_'); return a == b
later = []
for k, r in last.items():                                    # A
    if r['C1'] == 'UNKNOWN' and r['tree'] == 'ac' and r['region'].endswith('s') and not point(r['region']):
        if r['region'].startswith('free_m'): later.append(r)
        else: c1job(r, 'ac', 3600, 'A')
nA = len(jobs)
for n in OPEN:                                               # B
    for reg in RC['status'].get(n, {}).get('open', []):
        jobs.append(dict(id='B%04d' % len(jobs), kind='scan', cls=int(n[1:]), cap=7200, args=[n, T[n]['rows'], '600', 'mode=full', 'regions', 'sym', 'trees=none,ac', 'first', 'budget=6600', 'only=%s,%s' % (reg[1], reg[3])]))
MCR = json.load(open('ns_m_closed.json'))['closed_ranges']
for n in OPEN:                                               # B (second part): the same regions with m <= theta*lam when the range m >= theta*lam of the class is closed (Proposition 12.4)
    th = [lo for lo, hi in MCR.get(n, []) if hi == '1']
    if not th: continue
    from fractions import Fraction as Fr
    b = ns_m.block(dq.parse_S(T[n]['rows'])); th = Fr(th[0])
    for reg in RC['status'].get(n, {}).get('open', []):
        jobs.append(dict(id='B%04d' % len(jobs), kind='scan', cls=int(n[1:]), cap=7200, args=[n, T[n]['rows'], '600', 'mode=full', 'regions', 'sym', 'trees=none,ac', 'first', 'budget=6600', 'only=%s,%s' % (reg[1], reg[3]), 'rtag=mle%s' % str(th).replace('/', 'o')] + ['hyp=' + h for h in ns_m.hyps(b[0], b[1], Fr(0), th)]))
nB = len(jobs)
byreg = collections.defaultdict(list)
for k, r in last.items():
    if r['C1'] == 'FEASIBLE' and r['tree'] == 'ac' and len(r['conds']) == 2: byreg[(r['name'], r['region'], tuple(r['hyps']))].append(r)
for (n, reg, hy), L in byreg.items():                        # C
    if reg.startswith('act') and reg.endswith('s') and ('{%s,%s}' % (reg[3], reg[4])) in RC['status'].get(n, {}).get('open', []):
        for r in sorted(L, key=lambda x: -x['cuts'])[:4]: c1job(r, 'ac+hand', 3600, 'C')
nC = len(jobs)
M = {}
for l in open('ns_m.jsonl'):
    r = json.loads(l)
    if r['mode'] == 'diag' and not r['grid'].startswith('pt:'): M[r['cls']] = r
for n in OPEN:                                               # D
    r = M.get(int(n[1:]))
    if not r or not r['intervals'][-1][2]: continue
    b = r['block']
    for lo, hi, cl, *_ in r['intervals']:
        if cl: continue
        from fractions import Fraction as Fr
        for a_, b_ in ((Fr(lo), (Fr(lo) + Fr(hi)) / 2), ((Fr(lo) + Fr(hi)) / 2, Fr(hi))):
            tag = 'm%s_%s' % (str(a_).replace('/', 'o'), str(b_).replace('/', 'o'))
            jobs.append(dict(id='D%04d' % len(jobs), kind='scan', cls=int(n[1:]), cap=7200, args=[n, T[n]['rows'], '600', 'mode=full', 'sym', 'trees=none,ac', 'first', 'budget=6600', 'rtag=' + tag] + ['hyp=' + h for h in ns_m.hyps(b[0], b[1], a_, b_)]))
nD = len(jobs)
for (n, reg, hy), L in byreg.items():                        # E
    if reg == 'frees':
        S_ = sorted(L, key=lambda x: -x['cuts'])
        for r in S_[:3]: c1job(r, 'ac+hand', 3600, 'E')
        for r in S_[:1]: c1job(r, 'all', 7200, 'F')
nE = len(jobs)
for r in later: c1job(r, 'ac', 3600, 'G')                    # G: UNKNOWN T^ac instances on m-intervals
open(os.path.join(JOB, 'jobs.jsonl'), 'w').write(''.join(json.dumps(j) + '\n' for j in jobs))
print('open classes', len(OPEN), [n[1:] for n in OPEN]); print('jobs: A (UNKNOWN, T^ac)', nA, '| B (full-mode region scans)', nB - nA, '| C (ac+hand in open regions)', nC - nB, '| D (low m-intervals, full mode)', nD - nC, '| E/F (hypothesis-free, larger trees)', nE - nD, '| G (UNKNOWN on m-intervals)', len(jobs) - nE, '| total', len(jobs))
print('worst-case CPU hours', round(sum(j['cap'] for j in jobs) / 3600))
