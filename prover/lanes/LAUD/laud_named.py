#!/usr/bin/env python3
"""laud_named.py (L-AUD): named closures of the classes that are not covered by a certified cube; the master table.
   python3 laud_named.py SNAPDIR WORKDIR OUTDIR
Inputs: the snapshot (cube files, certification records, the closure lists of the lanes and of the lead), WORKDIR/cover_table.npz
(laud_cover_table.py), WORKDIR/cube_table.json (laud_cubes.py), WORKDIR/certindex.json (laud_certindex.py: field S of every
certificate file, mapped to a class with own canonical form).
For every class outside the certified cubes, and for every class named in a list of the lead or of lane L-QT, the closures
found, each with: source list, kind (finite = statement about finite covering families; sample = statement about sample
families only), lane, files, whether the field S of EVERY file is in the class, whether the md5 of every file equals the md5
in the list, and the referee records (by md5 of the file content) that re-certified the files.
Writes OUTDIR/master_summary.json, open_classes.json, unrefereed.json, named_closures.json, master_table.csv.gz."""
import sys, os, json, re, gzip, collections
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import laud_sym as sym
snap, work, out = sys.argv[1], sys.argv[2], sys.argv[3]
LANES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); NM = snap + '/named/'
A = np.fromfile(snap + '/classb_all.bin', dtype=np.uint64); n = len(A)
M = (A & np.uint64((1 << 36) - 1)).astype(np.int64); SH = ((A >> np.uint64(40)) & np.uint64(15)).astype(int); FO = ((A >> np.uint64(44)) & np.uint64(1)).astype(int)
SHN = ['6', '51', '42', '411', '222']
Z = np.load(work + '/cover_table.npz'); cnt = Z['cnt']; first = Z['first']
CT = json.load(open(work + '/cube_table.json')); cubes = CT['cubes']; ST = ['R34', 'R38', 'CERT', 'NONE']
ref_c = (cnt[0] + cnt[1]) > 0; cert_c = ref_c | (cnt[2] > 0); any_c = cert_c | (cnt[3] > 0)
IDX = json.load(open(work + '/certindex.json'))
byname = collections.defaultdict(list)
for k, r in IDX.items():
    if not k.startswith('REF_'): byname[k.split('/')[-1]].append(k)

# ---------------------------------------------------------------- referee records, by md5 of the certificate content
def jl(p):
    o = []
    for l in open(p):
        l = l.strip()
        if l.startswith('{'):
            try: o.append(json.loads(l))
            except Exception: o.append({'_text': l})
        elif l: o.append({'_text': l})
    return o
refmd5 = collections.defaultdict(set)
for r in jl(LANES + '/REF_29/out/recert.jsonl'):
    if r.get('result') == 's UNSATISFIABLE' and r.get('check') == 's VERIFIED': refmd5[r['cert_md5']].add('REF_29')
for r in jl(LANES + '/REF_35/ver.jsonl'):
    if r.get('result') in ('CERTIFIED', 'EMPTY CLAUSE'): refmd5[r['md5']].add('REF_35')
L = jl(LANES + '/REF_36/out/recert.jsonl')
for a, b in zip(L, L[1:]):
    if 'cert_md5' in a and 's UNSATISFIABLE' in b.get('_text', '') and 's VERIFIED' in b.get('_text', ''): refmd5[a['cert_md5']].add('REF_36')
for r in jl(LANES + '/REF_37/out/recert.jsonl'):
    if r.get('result') == 's UNSATISFIABLE' and r.get('check') == 's VERIFIED': refmd5[r['cert_md5']].add('REF_37')
for p in ('r41_verify_all.jsonl', 'r41_verify_t7.jsonl'):
    for r in jl(LANES + '/REF_41/' + p):
        if r.get('ok') is True and r.get('cadical') == 's UNSATISFIABLE' and r.get('drat') == 's VERIFIED': refmd5[r['md5']].add('REF_41')

# ---------------------------------------------------------------- closures
closures = collections.defaultdict(list); list_problems = []
def add(cls, source, kind, lane, files, md5s=None, note='', scope=None):
    """files: basenames or 'dir/basename' keys; md5s: parallel list (or None)."""
    recs = []; ok_S = True; ok_md5 = True; missing = []
    for i, f in enumerate(files):
        keys = [f] if f in IDX else byname.get(f, [])
        if not keys: missing.append(f); ok_S = False; continue
        if len(keys) > 1: list_problems.append('file name %s occurs in several directories: %s' % (f, keys))
        k = keys[0]; r = IDX[k]
        sm = (r.get('cls') == cls)
        if not sm: ok_S = False
        m5 = None
        if md5s is not None and i < len(md5s) and md5s[i]:
            m5 = (md5s[i] == r['md5'])
            if not m5: ok_md5 = False
        recs.append(dict(file=k, md5=r['md5'], S_class=r.get('cls'), S_matches=sm, S_identical_to_canonical=r.get('S_is_canonical'), md5_as_listed=m5, referees=sorted(refmd5.get(r['md5'], [])),
                         n_hyps=r.get('n_hyps'), n_nodes=r.get('n_nodes'), n_cuts=r.get('n_cuts')))
    refs = [set(x['referees']) for x in recs]
    allref = bool(recs) and not missing and all(refs)
    closures[cls].append(dict(source=source, kind=kind, lane=lane, n_files=len(files), missing_files=missing, S_all_match=ok_S and not missing, md5_all_as_listed=(ok_md5 if md5s is not None else None),
                              files_refereed=sum(1 for x in refs if x), all_files_refereed=allref, referees=sorted(set().union(*refs)) if refs else [], note=note, scope=scope, files=recs))

# F1 stars of lane L-QD (DPROOF 6.1; REF_29)
add(0, 'LQD/DPROOF.md 6.1 (S3c)', 'finite', 'L-QD', ['LQD/certs/starlem_12_123c_both_hand_vcol.json'], note='one certificate with leaf-order hypotheses (renaming argument in DPROOF)', scope='REF_29 report: S3c ref1')
add(2839, 'LQD/DPROOF.md 6.1 (S5c)', 'finite', 'L-QD', ['LQD/certs/starlem_12_12345c_both_hand_vcol.json'], note='one certificate with leaf-order hypotheses (renaming argument in DPROOF)', scope='REF_29 report: S5c ref1')
# F2 region trees of lane L-QR round 3 (RPROOF3; REF_35)
for c in (1, 2, 3, 11, 12, 23, 17, 19, 53):
    fs = sorted(k for k in IDX if re.match(r'LQR/certs/b%d_' % (100000 + c), k))
    add(c, 'LQR/REPORT3.md section 4 (region cover b%d_*)' % (100000 + c), 'finite', 'L-QR', fs, note='region cover by the two largest active diagonal cells; completeness of the cover not checked by L-AUD', scope='REF_35 report')
add(79, 'LQR/REPORT3.md section 3 (sample support 55, b1055_*)', 'finite', 'L-QR', sorted(k for k in IDX if k.startswith('LQR/certs/b1055_')), note='region cover; completeness not checked by L-AUD', scope='REF_35 report')
# F3 class 10 = sample support 8, lane L-QT (hypothesis-free file; REF_37 item (d))
add(10, 'LQT TPROOF 9 (sample support 8, s8_small_32_none.json)', 'finite', 'L-QT', ['LQT/certs/s8_small_32_none.json'], note='no hypothesis', scope='REF_37 report item (d)')
# F4 class 61 = 4-leaf star with centre, lane L-QT Theorem 11.2 (REF_36)
add(61, 'LQT TPROOF 11.2 (4-leaf star with centre: star_g1_12_ac + star_am_34)', 'finite', 'L-QT', ['LQT/certs/star_g1_12_ac.json', 'LQT/certs/star_am_34.json'], note='pair C1/C2 with leaf-order hypotheses', scope='REF_36 report')
# F5 row dichotomy, 75 classes (ns_closures.json; REF_37)
NS = json.load(open(NM + 'LQT/ns_closures.json'))
for r in NS:
    add(r['cls'], 'LQT/ns_closures.json (row dichotomy, Theorem 12.3)', 'finite', 'L-QT', [r['C1'], r['C2']], [r['C1_md5'], r['C2_md5']], note='pair C1/C2; order hypotheses WLOG', scope='REF_37 report (75 closures)')
    if sym.rows_to_mask(r['rows']) != int(M[r['cls']]): list_problems.append('ns_closures.json: rows of class %d are not the canonical mask' % r['cls'])
# F6 region covers of lane L-QT (ns_reg_closed.json; Theorem 12.5 = REF_37 extension for 4 classes; round 5 for 8493, 8494)
RG = json.load(open(NM + 'LQT/ns_reg_closed.json'))
for key, rowsl in RG['closed'].items():
    c = int(key[1:]); fs = []; ms = []
    for r in rowsl: fs += [r['C1'], r['C2']]; ms += [r.get('C1_md5'), r.get('C2_md5')]
    extra = RG.get('completed_by_m_intervals', {}).get(key)
    if extra:
        for row in extra['files']: fs += row[2:]; ms += [None, None]
    stt = RG['status'].get(key, {})
    add(c, 'LQT/ns_reg_closed.json (row dichotomy on a region cover%s)' % (' + m-intervals of Proposition 12.4' if extra else ''), 'finite', 'L-QT', fs, ms,
        note='list says orbits %s, open %s; completeness of the cover not checked by L-AUD' % (stt.get('orbits'), stt.get('open')), scope='REF_37 extension covers 47638, 47645, 54549, 250988 only')
    if stt.get('open'): list_problems.append('ns_reg_closed.json: class %d has a "closed" entry and open orbits %s' % (c, stt['open']))
# S1 sample families, Theorem 13.1 (sf_closed.json; REF_41 for 13 classes)
def walk(o, fs, ms):
    if isinstance(o, dict):
        for a, b in (('AW_files', 'AW_md5'), ('files', 'md5')):
            if a in o and isinstance(o[a], list): fs += o[a]; ms += (o.get(b) or [None] * len(o[a]))
        for a in ('C1', 'C2'):
            if a in o and isinstance(o[a], str): fs.append(o[a]); ms.append(o.get(a + '_md5'))
        for k, v in o.items():
            if k not in ('AW_files', 'AW_md5', 'files', 'md5'): walk(v, fs, ms)
    elif isinstance(o, list):
        for v in o: walk(v, fs, ms)
SF = json.load(open(NM + 'LQT/sf_closed.json'))
for key, r in SF.items():
    fs, ms = [], []; walk(r, fs, ms)
    add(r['cls'], 'LQT/sf_closed.json (Theorem 13.1: average word on t >= 2.04 lam + cover of t <= 2.04 lam)', 'sample', 'L-QT', fs, ms,
        note='closed_for_sample_families=%s; lo kind: %s; uses_AVG=%s' % (r.get('closed_for_sample_families'), (r.get('lo') or {}).get('kind'), r.get('uses_AVG')), scope='REF_41 report: 13 classes')
# S2 sample families, round 6 (sf_closed_new.json; unrefereed)
SFN = json.load(open(NM + 'LQT/sf_closed_new.json'))
for r in SFN:
    add(r['cls'], 'LQT/sf_closed_new.json (round 6, kind %s, theta %s)' % (r['kind'], r.get('theta')), 'sample', 'L-QT', r['files'], r['md5'], note='source %s' % r['source'], scope='no referee report')
    if sym.rows_to_mask(r['rows']) != int(M[r['cls']]): list_problems.append('sf_closed_new.json: rows of class %d are not the canonical mask' % r['cls'])
SFO = json.load(open(NM + 'LQT/sf_open_new.json'))
# S3 lead's average-word sweep, six cases with no hypothesis on t (aw_sweep_summary.json killed_no_t; files re-verified by REF_41)
AW = json.load(open(NM + 'LEAD_PM/aw_sweep_summary.json'))
for c in AW['killed_no_t']:
    add(c, 'LEAD_PM/aw_sweep (average word, six cases, no hypothesis on t)', 'sample', 'lead', ['LEAD_PM/aw_sweep/certs/c%d_AW_s00c%d.json' % (c, k) for k in range(6)], note='', scope='REF_41 report task 3: all AW files read and re-verified; six-case sets complete for 73 classes')

# S4 records of sf_new.jsonl that are not in the lane's tables (written after sf_closed_new.json)
_tabled = {r['cls'] for r in SFN} | {r['cls'] for r in SF.values()}
for l in open(NM + 'LQT/sf_new.jsonl'):
    r = json.loads(l)
    if r['cls'] in _tabled or r['kind'].startswith('OPEN'): continue
    add(r['cls'], 'LQT/sf_new.jsonl (record of kind %s, theta %s; NOT in sf_closed_new.json, class still listed in sf_open_new.json)' % (r['kind'], r.get('theta')), 'sample', 'L-QT',
        r.get('aw', []) + r.get('avg', []) + r.get('pair', []), note='file set taken from the record; no md5 in the record', scope='no referee report')
# F0 certificates found by their field S and named in no list for the class: a file without hypotheses, guarded facts and mixed
# rows proves K(S) for its support by itself (DPROOF Theorem 3.2)
_need = set(np.nonzero(~cert_c)[0].tolist())
for k in sorted(IDX):
    r = IDX[k]
    if k.startswith('REF_') or r.get('cls') not in _need: continue
    if r.get('n_hyps') == 0 and not r.get('ghyps') and not r.get('n_gcl') and not r.get('n_mrows') and r.get('n_nodes') and r.get('n_cuts') and r.get('minagr') is True:
        if any(len(x['files']) == 1 and x['files'][0]['file'] == k for x in closures.get(r['cls'], [])): continue
        add(r['cls'], 'found by L-AUD through the field S: hypothesis-free certificate %s' % k, 'finite', {'LQD': 'L-QD', 'LQR': 'L-QR', 'LQT': 'L-QT'}.get(k.split('/')[0], k.split('/')[0]), [k],
            note='no hypothesis, no guarded fact, no mixed row; the file is named in no closure list for this class', scope='referee record by md5, if any')

# ---------------------------------------------------------------- lead lists
CONS = json.load(open(NM + 'LEAD_PM/classb_residue_consolidated.json'))['rows']; cons = {r['cls']: r for r in CONS}
SURV = {r['cls']: r for r in json.load(open(NM + 'LEAD_PM/classb_new_survivors_after_pc.json'))}
UND = {r['cls']: r for r in json.load(open(NM + 'LEAD_PM/classb_undecided_after_pc.json'))}
NST = json.load(open(NM + 'LEAD_PM/classb_new_status.json'))
R3 = {r['cls']: r for r in json.load(open(NM + 'LQC/residue_new_round3.json'))}
SFNEW = collections.defaultdict(list)
for l in open(NM + 'LQT/sf_new.jsonl'): r = json.loads(l); SFNEW[r['cls']].append(r)
for name, Ld in (('consolidated', cons), ('new_survivors', SURV), ('undecided', UND)):
    for c, r in Ld.items():
        if int(M[c]) != r['mask']: list_problems.append('%s: class %d mask differs from the class list' % (name, c))

def cube_name(g): c = cubes[g]; return '%s %d' % (c['tag'], c['cube'])
def cover_info(c):
    d = {}
    for s in range(4):
        if cnt[s][c] > 0: d[ST[s]] = dict(cubes=int(cnt[s][c]), first=cube_name(int(first[s][c])), batch=cubes[int(first[s][c])]['batches'][:1], design=cubes[int(first[s][c])]['design'])
    return d
def best(cl, kind):
    """best closure of a kind: prefer S match and all files refereed"""
    L = [x for x in cl if x['kind'] == kind and x['S_all_match']]
    if not L: return None
    L.sort(key=lambda x: (not x['all_files_refereed'], -x['files_refereed']))
    return L[0]

interest = sorted(set(np.nonzero(~cert_c)[0].tolist()) | set(cons) | set(SURV) | set(UND) | set(closures))
table = {}
for c in interest:
    cl = closures.get(c, [])
    bf, bs = best(cl, 'finite'), best(cl, 'sample')
    cov = cover_info(c)
    if ref_c[c]: fin = 'refereed cube'
    elif cert_c[c]: fin = 'certified cube, unrefereed'
    elif bf and bf['all_files_refereed']: fin = 'named finite closure, files re-certified by ' + '+'.join(bf['referees'])
    elif bf: fin = 'named finite closure, unrefereed (%d of %d files with a referee record)' % (bf['files_refereed'], bf['n_files'])
    else: fin = 'none'
    if bs and bs['all_files_refereed']: sam = 'sample-family closure, files re-certified by ' + '+'.join(bs['referees'])
    elif bs: sam = 'sample-family closure, unrefereed (%d of %d files with a referee record)' % (bs['files_refereed'], bs['n_files'])
    else: sam = 'none'
    lists = [nm_ for nm_, Ld in (('consolidated', cons), ('new_survivors', SURV), ('undecided', UND)) if c in Ld]
    table[c] = dict(cls=c, mask=int(M[c]), rows=sym.rows(int(M[c])), shape=SHN[SH[c]], forcing=bool(FO[c]), cells=bin(int(M[c])).count('1'), cube_cover=cov,
                    finite_status=fin, sample_status=sam, lead_lists=lists, lead_status=(cons[c]['status'] if c in cons else None),
                    closures=[{k: v for k, v in x.items() if k != 'files'} for x in cl],
                    bad_closures=[x['source'] for x in cl if not x['S_all_match'] or x['md5_all_as_listed'] is False])
json.dump(dict(classes=table, closure_files={str(c): closures[c] for c in closures}, list_problems=list_problems), open(out + '/named_closures.json', 'w'))

# ---------------------------------------------------------------- counts
U = [c for c in interest if not cert_c[c]]
S = collections.OrderedDict()
S['snapshot'] = open(snap + '/SNAPSHOT_TIME.txt').read().split('\n')[0]
S['classes'] = n
S['cube_cover'] = json.load(open(work + '/cover_counts.json'))
S['not_in_certified_cube'] = len(U)
fin_ref = [c for c in U if table[c]['finite_status'].startswith('named finite closure, files re-certified')]
fin_unref = [c for c in U if table[c]['finite_status'].startswith('named finite closure, unrefereed')]
nofin = [c for c in U if table[c]['finite_status'] == 'none']
S['not_in_certified_cube_split'] = collections.OrderedDict([
    ('named_finite_closure_all_files_refereed', len(fin_ref)), ('named_finite_closure_not_fully_refereed', len(fin_unref)), ('no_finite_closure', len(nofin)),
    ('no_finite_closure__sample_closure_refereed', len([c for c in nofin if table[c]['sample_status'].startswith('sample-family closure, files re-certified')])),
    ('no_finite_closure__sample_closure_unrefereed', len([c for c in nofin if table[c]['sample_status'].startswith('sample-family closure, unrefereed')])),
    ('no_finite_closure__no_sample_closure', len([c for c in nofin if table[c]['sample_status'] == 'none'])),
    ('no_finite_closure__in_uncertified_cube', len([c for c in nofin if any_c[c]]))])
S['finite_family_accounting_all_classes'] = collections.OrderedDict([
    ('refereed_cube', int(ref_c.sum())), ('certified_cube_unrefereed_only', int((cert_c & ~ref_c).sum())),
    ('named_finite_closure_refereed', len(fin_ref)), ('named_finite_closure_unrefereed', len(fin_unref)), ('no_finite_closure', len(nofin))])
S['closures_with_support_mismatch_or_missing_file'] = {str(c): table[c]['bad_closures'] for c in interest if table[c]['bad_closures']}
S['list_problems'] = list_problems
S['cube_table_problems'] = CT['problems']
# cross-checks
x = collections.OrderedDict()
k2 = [c for c in cons if 'killed at depth 2' in cons[c]['status']]
x['consolidated_rows'] = len(cons); x['consolidated_killed_at_depth2_rows'] = len(k2)
x['consolidated_killed_at_depth2_in_refereed_depth2_cube'] = len([c for c in k2 if cnt[1][c] > 0 and Z['cnt_d2'][c] > 0])
x['consolidated_killed_at_depth2_not_in_refereed_cube'] = [c for c in k2 if not ref_c[c]]
x['consolidated_named_rows'] = len(cons) - len(k2)
x['consolidated_named_rows_in_certified_cube'] = {str(c): cover_info(c) for c in cons if c not in k2 and cert_c[c]}
x['new_survivors'] = len(SURV); x['new_survivors_in_certified_cube'] = {str(c): cover_info(c) for c in SURV if cert_c[c]}
x['new_survivors_in_uncertified_cube_only'] = {str(c): cover_info(c) for c in SURV if any_c[c] and not cert_c[c]}
x['undecided'] = len(UND); x['undecided_now'] = {str(c): dict(cube_cover=cover_info(c), finite=table[c]['finite_status'], sample=table[c]['sample_status'],
                                                              sf_new=[r['kind'] for r in SFNEW.get(c, [])], sf_open_new=(c in {r['cls'] for r in SFO})) for c in sorted(UND)}
x['overlaps_between_lead_lists'] = dict(consolidated_new=len(set(cons) & set(SURV)), consolidated_undecided=len(set(cons) & set(UND)), new_undecided=len(set(SURV) & set(UND)))
x['not_in_certified_cube_and_in_no_lead_list'] = [c for c in U if not table[c]['lead_lists']]
x['sf_closed_new_classes'] = len(SFN); x['sf_open_new_classes'] = [r['cls'] for r in SFO]
x['sf_closed_new_not_in_new_lists'] = sorted({r['cls'] for r in SFN} - set(SURV) - set(UND)); x['new_lists_not_in_sf_closed_or_open'] = sorted((set(SURV) | set(UND)) - {r['cls'] for r in SFN} - {r['cls'] for r in SFO})
x['sf_closed_and_sf_open_both'] = sorted({r['cls'] for r in SFN} & {r['cls'] for r in SFO})
x['sf_closed_json_classes'] = sorted(r['cls'] for r in SF.values())
x['sf_closed_json_and_sf_open_new_both'] = sorted({r['cls'] for r in SF.values()} & {r['cls'] for r in SFO})
x['classes_with_duplicate_sf_new_rows'] = {str(c): [r['kind'] for r in v] for c, v in SFNEW.items() if len(v) > 1}
x['lead_new_status_counts'] = {k: len(v) for k, v in NST.items() if isinstance(v, list)}
x['lead_new_status_open_but_lane_closed_sample'] = len([c for c in NST['open'] if c in {r['cls'] for r in SFN}])
x['consolidated_status_stale'] = {str(c): dict(lead=cons[c]['status'][:110], audit=table[c]['finite_status']) for c in cons if 'unrefereed' in cons[c]['status'] and 'SAMPLE' not in cons[c]['status']
                                  and table[c]['finite_status'].startswith('named finite closure, files re-certified')}
x['only_closure_is_sample_family'] = len([c for c in nofin if table[c]['sample_status'] != 'none'])
x['closed_by_both_cube_and_named_finite'] = len([c for c in interest if cert_c[c] and best(closures.get(c, []), 'finite')])
S['cross_checks'] = x
json.dump(S, open(out + '/master_summary.json', 'w'), indent=1)

# ---------------------------------------------------------------- open classes (definitive list)
def tried(c):
    t = collections.OrderedDict()
    t['cubes'] = 'in no cube of a certified batch' + ('; inside uncertified cube(s) ' + cover_info(c)['NONE']['first'] if any_c[c] else '')
    if c in cons: t['lead_consolidated'] = cons[c]['status']; t['depth2_engine'] = dict(RG=cons[c]['RG'], RGL=cons[c]['RGL'], S=cons[c]['S'])
    if c in R3: t['depth2_engine'] = dict(RG=R3[c]['design_RG'], RGL=R3[c]['design_RGL'], S=R3[c]['design_S'])
    if c in SURV: t['depth1'] = 'FEASIBLE at depth 1 (new survivor after the PC runs)'
    if c in UND: t['depth1'] = 'undecided at depth 1 (cap)'
    if c in SFNEW: t['LQT_round6'] = [dict(kind=r['kind'], steps=r.get('steps')) for r in SFNEW[c]]
    for k in ('killed_no_t', 'killed_t_ge_102', 'partial'):
        if c in AW.get(k, []): t['lead_average_word_sweep'] = k
    if ('c%d' % c) in RG['status']: t['LQT_region_cover'] = RG['status']['c%d' % c]
    return t
def entry(c):
    e = collections.OrderedDict(cls=c, mask=int(M[c]), rows=sym.rows(int(M[c])), shape=SHN[SH[c]], forcing=bool(FO[c]), cells=bin(int(M[c])).count('1'))
    e['finite_status'] = table[c]['finite_status']; e['sample_status'] = table[c]['sample_status']
    e['sample_closures'] = [dict(source=x['source'], files=x['n_files'], files_with_referee_record=x['files_refereed'], referees=x['referees']) for x in closures.get(c, []) if x['kind'] == 'sample']
    e['tried'] = tried(c); return e
O = collections.OrderedDict()
O['note'] = ('Classes of class (b) that lie in no cube of a certified batch of the snapshot and have no named closure for finite covering families. '
             'A = no closure of any kind; B = closed for sample families only (unrefereed files); C = closed for sample families only (files re-certified by REF_41). '
             'Snapshot ' + S['snapshot'])
O['A_no_closure_of_any_kind'] = [entry(c) for c in nofin if table[c]['sample_status'] == 'none']
O['B_sample_family_closure_only_unrefereed'] = [entry(c) for c in nofin if table[c]['sample_status'].startswith('sample-family closure, unrefereed')]
O['C_sample_family_closure_only_refereed'] = [entry(c) for c in nofin if table[c]['sample_status'].startswith('sample-family closure, files re-certified')]
O['closed_for_finite_families_but_listed_open_or_undecided_by_lead_or_lane'] = [dict(cls=c, rows=table[c]['rows'], finite_status=table[c]['finite_status'], closure=[x['source'] for x in closures[c] if x['kind'] == 'finite'], lane_list=('sf_open_new.json' if c in {r['cls'] for r in SFO} else None), lead_new_status=('open' if c in NST['open'] else None)) for c in U if table[c]['finite_status'] != 'none' and (c in {r['cls'] for r in SFO} or c in NST['open'])]
_t13 = {r['cls'] for r in SF.values()}
O['C_split'] = dict(theorem_13_1_classes_with_class_level_verdict_of_REF_41=sorted(e['cls'] for e in O['C_sample_family_closure_only_refereed'] if e['cls'] in _t13),
                    lead_average_word_sweep_files_reverified_by_REF_41_no_class_level_verdict=sorted(e['cls'] for e in O['C_sample_family_closure_only_refereed'] if e['cls'] not in _t13))
O['counts'] = {k: len(v) for k, v in O.items() if isinstance(v, list)}; O['counts']['C_split'] = {k: len(v) for k, v in O['C_split'].items()}
json.dump(O, open(out + '/open_classes.json', 'w'), indent=1)

# ---------------------------------------------------------------- unrefereed: classes whose every closure is unrefereed, grouped by what would have to be refereed
UR = collections.OrderedDict(); UR['note'] = 'Classes whose every closure (cube or named file set) lacks a referee record, grouped by the batch or file list that would have to be refereed. Snapshot ' + S['snapshot']
# for every unrefereed certified batch: the classes (outside refereed cubes) that its cubes cover; a cube lying in several
# certified records is counted under the widest one
def widest(g):
    bs = cubes[g]['batches']; return max(bs, key=lambda b: int(b.split('..')[1]) - int(b.split()[1].split('..')[0])) if bs else None
need = cert_c & ~ref_c
P = np.fromfile(work + '/pairs.bin', dtype=np.uint32).reshape(-1, 2)
cstat = np.array([ST.index(c['status']) for c in cubes]); sel = need[P[:, 0]] & (cstat[P[:, 1]] == 2)
cb = collections.defaultdict(set)
for cl_, g_ in P[sel].tolist(): cb[cl_].add(widest(g_))
del P
with_named = [c for c in cb if c in closures and best(closures[c], 'finite') and best(closures[c], 'finite')['all_files_refereed']]
cover_b = collections.Counter(); only_b = collections.Counter()
for c, bs in cb.items():
    for b_ in bs: cover_b[b_] += 1
    if len(bs) == 1: only_b[next(iter(bs))] += 1
rem = {c: bs for c, bs in cb.items()}; greedy = []
while rem:
    cc = collections.Counter()
    for bs in rem.values(): cc.update(bs)
    b_, k_ = min(cc.items(), key=lambda kv: (-kv[1], kv[0])); greedy.append([b_, k_]); rem = {c: bs for c, bs in rem.items() if b_ not in bs}
UR['A_classes_in_certified_cubes_but_in_no_refereed_cube'] = len(cb)
UR['A_of_these_with_a_refereed_named_finite_closure'] = sorted(with_named)
UR['A_classes_all_of_whose_covering_cubes_lie_in_one_unrefereed_batch'] = sum(only_b.values())
UR['A_unrefereed_batches'] = collections.OrderedDict((b_, dict(design=next(x['design'] for x in CT['batches'] if '%s %d..%d' % (x['tag'], x['first'], x['last']) == b_),
                                                                classes_covered=cover_b[b_], classes_covered_by_this_batch_only=only_b.get(b_, 0))) for b_, _ in sorted(cover_b.items(), key=lambda kv: (-kv[1], kv[0])))
UR['A_greedy_smallest_set_of_batches_covering_all'] = greedy
UR['A_unrefereed_certified_batches_in_all'] = len([x for x in CT['batches'] if x['certified'] and not x['referee']])
UR['B_named_finite_closure_unrefereed'] = [dict(cls=c, rows=table[c]['rows'], closure=[dict(source=x['source'], files=x['n_files'], files_with_referee_record=x['files_refereed'], referees=x['referees']) for x in closures[c] if x['kind'] == 'finite']) for c in fin_unref]
g3 = collections.defaultdict(list)
for c in nofin:
    bs = best(closures.get(c, []), 'sample')
    if bs and not bs['all_files_refereed']: g3[bs['source']].append(c)
UR['C_sample_family_closure_unrefereed__by_list'] = collections.OrderedDict((k, dict(classes=len(v), cls=v)) for k, v in sorted(g3.items(), key=lambda kv: -len(kv[1])))
UR['D_uncertified_cubes_covering_classes_outside_certified_cubes'] = {str(c): cover_info(c)['NONE'] for c in U if any_c[c]}
json.dump(UR, open(out + '/unrefereed.json', 'w'), indent=1)

# ---------------------------------------------------------------- master table of all classes (compressed csv)
with gzip.open(out + '/master_table.csv.gz', 'wt') as f:
    f.write('cls,mask,shape,forcing,n_R34_cubes,first_R34,n_R38_cubes,first_R38,n_cert_unrefereed_cubes,first_cert_unrefereed,n_uncertified_cubes,first_uncertified,finite_status,sample_status\n')
    for c in range(n):
        fl = [(int(cnt[s][c]), cube_name(int(first[s][c])) if cnt[s][c] > 0 else '') for s in range(4)]
        if c in table: fin, sam = table[c]['finite_status'], table[c]['sample_status']
        else: fin, sam = ('refereed cube' if ref_c[c] else 'certified cube, unrefereed'), ''
        f.write('%d,%d,%s,%d,%s,"%s","%s"\n' % (c, int(M[c]), SHN[SH[c]], FO[c], ','.join('%d,%s' % x for x in fl), fin, sam))
print(json.dumps({k: v for k, v in S.items() if k not in ('cross_checks',)}, indent=1)[:6000])
print(json.dumps({k: v for k, v in x.items() if k not in ('undecided_now',)}, indent=1)[:9000])
print('open counts', O['counts'])
