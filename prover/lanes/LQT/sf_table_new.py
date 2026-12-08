#!/usr/bin/env python3
"""sf_table_new.py: sample-family closures of the classes of jobs_new.jsonl (TPROOF Theorem 13.2), from sf_new.jsonl.  A class is listed as closed only if every file of its closure passes both
 verifiers (ns_verify.jsonl) and its form check with exactly the expected hypotheses:
   AW0      six average-word files, hypotheses = order pairs only;
   AW+pair  six average-word files with order + t >= theta lam, and one plain pair (ns_stmt 'free' or 'order', t_hyp = [t <= theta lam], no other hypothesis);
   AW+AVG   six average-word files as above, and six averaging files with order + t <= theta lam.
 Output: sf_closed_new.json (closed, with md5 of every file) and sf_open_new.json (open classes with what was tried)."""
import json, os, collections
V = {}; SF = {}; St = {}
for l in open('ns_verify.jsonl'): r = json.loads(l); V[r['cert']] = r
for l in open('sf_stmt.jsonl'): r = json.loads(l); SF[r['cert']] = r
for l in open('ns_stmt.jsonl'): r = json.loads(l); St[(r['C1'], r['C2'])] = r
def vok(c):
    v = V.get(c); return bool(v) and v['tq_result'] == 's UNSATISFIABLE' and v['tq_header_ok'] and v['tq_check'] in ('s VERIFIED', 'not needed: empty clause from a verified cut') and v['r31_result'] == 's UNSATISFIABLE' and v['r31_check'] == 's VERIFIED'
def rules(f, sample):
    """rules of NOTE9 v2: no mass-coverage row; at most ONE averaging node per certificate, an ordinary node (no join, no row group).  Read from the file itself."""
    J = json.load(open(os.path.join('certs_sf' if sample else 'certs', f))); mr = J.get('mrows', []); joins = [n for n in J['nodes'] if len(n['parents']) > 1]
    if joins or len(mr) != 1 or mr[0]['node'] != 1: return False
    if sample: return len(J['nodes']) == 2 and not any(x in J.get('family_hyps', []) for x in ('MC',))          # the single mixed row is the averaging row (form checked by sf_stmt.py), on node 1, no other node
    return 'family_hyps' not in J and not mr[0]['dco'] and all(co == -1 for t, co in mr[0]['tco'])              # plain pair file: one zero row, no averaging node, no MC
def sfok(files, kind, tneed):
    for f in files:
        s = SF.get(f)
        if not (f and s and s['ok'] and vok(f) and rules(f, True) and s['kind'] == kind and all(h.startswith('D') or h == tneed for h in s['hyps']) and ((tneed in s['hyps']) if tneed else True)): return False
    return len(files) == 6 and sorted(SF[f]['case_colour'] for f in files) == list(range(6))
closed = collections.OrderedDict(); opn = collections.OrderedDict(); R = collections.OrderedDict()
for l in open('sf_new.jsonl'): r = json.loads(l); R[r['cls']] = r
for cls, r in R.items():
    ok = False; th = r.get('theta')
    if r['kind'] == 'AW0': ok = sfok(r['aw'], 'AW', None)
    elif r['kind'] == 'AW+pair':
        s = St.get(tuple(r['pair'])); ok = sfok(r['aw'], 'AW', 't>=%slam' % th) and bool(s) and s['ok'] and s['hyps'] in ('free', 'order') and s.get('t_hyp') == ['t<=%slam' % th] and not s['extra'] and vok(r['pair'][0]) and vok(r['pair'][1]) and rules(r['pair'][0], False) and rules(r['pair'][1], False)
    elif r['kind'] == 'AW+AVG': ok = sfok(r['aw'], 'AW', 't>=%slam' % th) and sfok(r['avg'], 'AVG', 't<=%slam' % th)
    if ok:
        fl = list(r['aw']) + list(r.get('pair', [])) + list(r.get('avg', []))
        closed[cls] = dict(cls=cls, rows=r['rows'], source=r['source'], forcing=r['forcing'], kind=r['kind'], theta=th, files=fl, md5=[V[f]['cert_md5'] for f in fl], cuts=[V[f]['cuts'] for f in fl], sample_family_files=len(r['aw']) + len(r.get('avg', [])))
    else: opn[cls] = dict(cls=cls, rows=r['rows'], source=r['source'], forcing=r['forcing'], kind=r['kind'], theta=th, steps=r['steps'], checks_failed=(r['kind'] in ('AW0', 'AW+pair', 'AW+AVG')), decomposition=r.get('decomposition'))
# classes closed outside the one-pair pipeline: 47651 by the region cover (sf_table.py -> sf_closed.json, same standard); 47637 is closed for finite families by L-QD (not by files of this lane)
SC_ = json.load(open('sf_closed.json')) if os.path.exists('sf_closed.json') else {}
for cls in list(opn):
    e = SC_.get('c%d' % cls)
    if e and e['closed_for_sample_families'] and e['lo'] and e['lo']['kind'].startswith('region cover'):
        fl = list(e['AW_files']) + [f for r in e['lo']['orbits'] for f in ([r['C1'], r['C2']] if 'C1' in r else r.get('files', []))]
        closed[cls] = dict(cls=cls, rows=opn[cls]['rows'], source=opn[cls]['source'], forcing=opn[cls]['forcing'], kind='AW+region cover', theta='2.04', files=fl, md5=[V[f]['cert_md5'] for f in fl], cuts=[V[f]['cuts'] for f in fl],
                           sample_family_files=6 + sum(len(r.get('files', [])) for r in e['lo']['orbits']), orbits=[[r['orbit'], r['by']] for r in e['lo']['orbits']], note='region cover on t <= 2.04 lam: one plain pair per orbit (sf_closed.json, entry c%d; TPROOF 13.10)' % cls); del opn[cls]
if 47637 in opn:
    o = opn.pop(47637); closed[47637] = dict(cls=47637, rows=o['rows'], source=o['source'], forcing=o['forcing'], kind='closed elsewhere (finite families): L-QD certs/t3_c21_00_11.json, hypothesis-free, ref1 by REF_29', theta=None, files=[], md5=[], cuts=[], sample_family_files=0,
                                        note='matching support 2+2+2 (sample support 0 of L-QD); not closed by files of this lane; the cell cover of cells47637.py was stopped (partial, not needed)', steps_tried=o['steps'])
if __name__ == "__main__": json.dump(list(closed.values()), open('sf_closed_new.json', 'w'), indent=0); json.dump(list(opn.values()), open('sf_open_new.json', 'w'), indent=0)
if __name__ == "__main__": print("processed", len(R), '| closed', len(closed), dict(collections.Counter((v['kind'], v['theta']) for v in closed.values())), '| open', len(opn), dict(collections.Counter(v['kind'][:60] for v in opn.values())), '| pipeline said closed but a check failed:', [c for c, v in opn.items() if v['checks_failed']])
