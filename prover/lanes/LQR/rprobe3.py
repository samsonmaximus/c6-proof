# rprobe3.py (L-QR): T(d,c2) with the scheme hypotheses plus extra comparisons 'xy<=zw;...' (rtree.parse_hyps syntax).
#   python3 rprobe3.py IDX d c2 scheme 'extra' tl [export] [mode=hand|ggg]
import sys, json
import rlist, rtree, rsum
idx, d, c2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); scheme = sys.argv[4]; tl = float(sys.argv[6]); mode = 'hand'
for a in sys.argv[7:]:
    if a.startswith('mode='): mode = a[5:]
e = rlist.load('all')[idx]; S = e['S']; m = e['miss'][0] if len(e['miss']) == 1 else None; cell, c, L2, hyps = rsum.instance(S, m, d, c2, mode, scheme)
hyps = hyps + rtree.parse_hyps(sys.argv[5], S)
tag = 'r%d_%s_%d%d_%s_%s' % (idx, scheme, d, c2, mode, sys.argv[5].replace('<=', 'le').replace(';', '_').replace('+', 'p'))
rec, I = rtree.run(S, cell, c, L2, hyps, tl, tag, export=('certs/%s.json' % tag) if 'export' in sys.argv else None, log=rtree.SCR + 'probe.jsonl')
rec.pop('l2'); rec.pop('hyps'); print(json.dumps(rec))
