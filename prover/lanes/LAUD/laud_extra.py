#!/usr/bin/env python3
"""laud_extra.py (L-AUD): further cross-checks.   python3 laud_extra.py SNAPDIR WORKDIR OUT.json
1. the referee queue REF_38/ver/todo3.jsonl (snapshot copy) against the certified batches without referee record;
2. the certification records of the PC runs (pc_jobs/LQC_cover_pc/results/results_cert_pc.jsonl) against the merged records;
3. engine verdicts of the lane (LQC/state_*/status.npy, read LIVE, not from the snapshot) against the certified cubes:
   no class with a FEASIBLE verdict at depth 1 may lie in a certified depth-1 cube;
4. the 200 sample supports of LQD/classb_sample200.json mapped to classes with own canonical form;
5. cubes s7 0..89 equal to cubes s6 0..89;
6. classes only in unrefereed certified cubes: how many rest on depth-2 cubes alone."""
import sys, os, json, glob, collections, struct
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import laud_sym as sym
snap, work, outp = sys.argv[1], sys.argv[2], sys.argv[3]
LANES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); ROOT = os.path.join(LANES, '..', '..')
R = collections.OrderedDict()
CT = json.load(open(work + '/cube_table.json'))
unref = {(b['tag'], b['first'], b['last']): b for b in CT['batches'] if b['certified'] and not b['referee']}
T = {(r['tag'], r['first'], r['last']): r for r in map(json.loads, open(snap + '/named/REF/todo3.jsonl'))}
R['referee_queue_todo3'] = dict(unrefereed_certified_batches=len(unref), queue_entries=len(T), unrefereed_not_in_queue=sorted(map(list, set(unref) - set(T))), queue_not_unrefereed=sorted(map(list, set(T) - set(unref))),
                                md5_differs=[list(k) for k in set(T) & set(unref) if T[k]['md5'] != unref[k]['md5']])
lane = {(r['tag'], r['first_cube'], r['last_cube']): r for r in map(json.loads, open(snap + '/results_cert.jsonl'))}
p = ROOT + '/pc_jobs/LQC_cover_pc/results/results_cert_pc.jsonl'
if os.path.exists(p):
    pc = [json.loads(l) for l in open(p) if l.strip()]
    R['pc_records'] = dict(records=len(pc), certified=sum(1 for r in pc if r.get('certified')), missing_in_lane_file=[r['name'] for r in pc if (r['tag'], r['first_cube'], r['last_cube']) not in lane],
                           md5_or_header_differs=[r['name'] for r in pc if (r['tag'], r['first_cube'], r['last_cube']) in lane and (lane[(r['tag'], r['first_cube'], r['last_cube'])]['md5'], lane[(r['tag'], r['first_cube'], r['last_cube'])]['header']) != (r['md5'], r['header'])])
Z = np.load(work + '/cover_table.npz'); cnt = Z['cnt']; d1 = Z['cnt_d1'] > 0; d2 = Z['cnt_d2'] > 0; ref = (cnt[0] + cnt[1]) > 0; cert = ref | (cnt[2] > 0); n = len(d1)
D2 = {'rgtest', 'rg', 'rgl', 's', 's6', 's7', 's8', 'rg3'}; feas = np.zeros(n, bool); unk = feas.copy(); drv = feas.copy(); f2 = {}
for d in sorted(glob.glob(LANES + '/LQC/state_*')):
    t = os.path.basename(d)[6:]
    try: s = np.load(d + '/status.npy')
    except Exception: continue
    if t in D2: f2[t] = (s == -1)
    else: feas |= s == -1; unk |= s == -2; drv |= s > 0
R['engine_verdicts_live'] = collections.OrderedDict([
    ('feasible_depth1_some_run', int(feas.sum())), ('feasible_depth1_inside_certified_depth1_cube_MUST_BE_0', int((feas & d1).sum())), ('feasible_depth1_inside_certified_depth2_cube', int((feas & d2).sum())),
    ('marked_covered_by_the_driver_but_in_no_certified_depth1_cube', int((drv & ~d1).sum())),
    ('outside_certified_cubes__feasible_depth1', int((~cert & feas).sum())), ('outside_certified_cubes__unknown_only', np.nonzero(~cert & ~feas & unk)[0].tolist()),
    ('outside_certified_cubes__never_processed', int((~cert & ~feas & ~unk).sum())),
    ('depth2_feasible_inside_certified_depth2_cube', {t: np.nonzero(v & d2)[0].tolist() for t, v in f2.items() if (v & d2).any()})])
raw = open(snap + '/classb_all.bin', 'rb').read(); M = [x & ((1 << 36) - 1) for x in struct.unpack('<%dQ' % (len(raw) // 8), raw)]; idx = {m: i for i, m in enumerate(M)}
S200 = json.load(open(LANES + '/LQD/classb_sample200.json')); mp = [idx.get(sym.canon(s['mask'])) for s in S200]
R['sample200'] = dict(not_in_class_list=mp.count(None), distinct_classes=len(set(mp)), outside_certified_cubes={str(k): c for k, c in enumerate(mp) if c is not None and not cert[c]},
                      lead_note_mapping_ok=all(mp[k] == v for k, v in {5: 0, 8: 10, 16: 26, 21: 11, 22: 53, 23: 3, 30: 47638, 42: 47645, 55: 79, 57: 417, 94: 986}.items()))
a = [json.loads(l) for l in open(snap + '/cubes_s6.jsonl')]; b = [json.loads(l) for l in open(snap + '/cubes_s7.jsonl')]
R['s7_0_89_equal_s6_0_89'] = [(x['pos'], x['neg']) for x in a[:90]] == [(x['pos'], x['neg']) for x in b[:90]]
need = cert & ~ref
R['only_unrefereed_cubes'] = dict(classes=int(need.sum()), with_a_certified_depth1_cube=int((need & d1).sum()), depth2_cubes_only=int((need & ~d1).sum()))
json.dump(R, open(outp, 'w'), indent=1); print(json.dumps(R, indent=1)[:3000])
