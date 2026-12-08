# rprobeq.py (L-QR round 2): batch of quick probes.  The hand tree T(d,c2) with the scheme hypotheses plus extra hypotheses, one run per spec.
#   python3 rprobeq.py IDX d c2 cap 'spec' 'spec' ...     (spec in rtree.parse_hyps syntax, '-' = none)   -> logs/probe2.jsonl (scratch copy)
import sys, json, time
import rlist, rtree, rsum
idx, d, c2, cap = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
e = rlist.load('all')[idx]; S = e['S']; m = e['miss'][0] if len(e['miss']) == 1 else None
for spec in sys.argv[5:]:
    cell, c, L2, hyps = rsum.instance(S, m, d, c2, 'hand', 'diag'); hyps = hyps + rtree.parse_hyps(spec, S)
    try: rec, I = rtree.run(S, cell, c, L2, hyps, cap, 'probe2_%d_%d%d_%s' % (idx, d, c2, spec), log=None)
    except Exception as ex: rec = dict(result='ERROR ' + repr(ex)[:100], sec=0, cuts=0)
    out = dict(idx=idx, d=d, c2=c2, xh=spec, cap=cap, result=rec['result'], sec=rec['sec'], cuts=rec['cuts'], D=rec.get('D'), active=len(rec.get('active', [])) if rec['result'] == 'FEASIBLE' else None)
    open(rtree.SCR + 'probe2.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out)[:260], flush=True)
