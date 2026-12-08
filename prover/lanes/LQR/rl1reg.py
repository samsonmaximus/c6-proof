# rl1reg.py (L-QR): the generic depth-1 design (one coverage word for EVERY cell (a,b;c), coupled through D) inside a region of a scheme,
#   or with no hypothesis (d = c2 = -1).     python3 rl1reg.py IDX d c2 scheme DESIGN tl
import sys, json
import rlist, rtree, rsum, gen
idx, d, c2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); scheme = sys.argv[4]; design = sys.argv[5]; tl = float(sys.argv[6])
e = rlist.load()[idx]; S = e['S']; m = e['miss'][0] if len(e['miss']) == 1 else None
hyps = rsum.instance(S, m, d, c2, 'hand', scheme)[3] if d >= 0 else []
tag = 'r%d_%s_reg%d%d_%s' % (idx, scheme, d, c2, design) if d >= 0 else 'r%d_free_%s' % (idx, design)
rec, I = gen.run(S, design, tl, tag=tag, export='certs/%s.json' % tag, verbose=50, hyps=hyps)
rec['idx'] = idx; rec['hyps'] = [[[[list(k), v] for k, v in co.items()], ka] for co, ka in hyps]
open(rtree.SCR + 'l1reg.jsonl', 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:600])
