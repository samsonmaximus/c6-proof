# rprobe.py (L-QR): probe T(d,c2) with the sum hypotheses plus margins  s_y - s_x >= lam/den  for listed pairs x<y ("x<y,x<y").
#   python3 rprobe.py IDX d c2 'x<y,..' den tl
import sys, json
import rlist, rtree, rsum
idx, d, c2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); den = int(sys.argv[5]); tl = float(sys.argv[6])
e = rlist.load()[idx]; S = e['S']; m = e['miss'][0]; cell, c, L2, hyps = rsum.instance(S, m, d, c2)
for pr in sys.argv[4].split(','):
    x, y = map(int, pr.split('<')); co = {}
    for s, sg in (((m, y), 1), ((y, m), 1), ((m, x), -1), ((x, m), -1)):
        if s in S: co[s] = co.get(s, 0) + sg * den
    hyps.append((co, 1))
rec, I = rtree.run(S, cell, c, L2, hyps, tl, 'probe_%d_%d%d_%s_%d' % (idx, d, c2, sys.argv[4], den), log=rtree.SCR + 'probe.jsonl')
rec.pop('l2'); rec.pop('hyps'); print(json.dumps(rec))
