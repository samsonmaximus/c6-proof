# rprobe2.py (L-QR): probe T(d,c2) (diag scheme) with margins D(x,x) - D(y,y) >= lam/den for listed 'x>y' pairs.
#   python3 rprobe2.py IDX d c2 'x>y,..' den tl
import sys, json
import rlist, rtree, rsum
idx, d, c2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); den = int(sys.argv[5]); tl = float(sys.argv[6])
e = rlist.load()[idx]; S = e['S']; m = e['miss'][0]; cell, c, L2, hyps = rsum.instance(S, m, d, c2, 'hand', 'diag')
for pr in sys.argv[4].split(','):
    x, y = map(int, pr.split('>')); hyps.append(({(x, x): den, (y, y): -den}, 1))
rec, I = rtree.run(S, cell, c, L2, hyps, tl, 'probe2_%d_%d%d_%s_%d' % (idx, d, c2, sys.argv[4], den), log=rtree.SCR + 'probe.jsonl')
rec.pop('l2'); rec.pop('hyps'); print(json.dumps(rec))
