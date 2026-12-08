# rs5like.py (L-QR): the S5 pattern on a support with one missing diagonal colour m: tree (d,d;c2), level 2 'hand', hypotheses
#   "d and c2 are the two smallest among the colours != m" in the row profile D(m,.) and the column profile D(.,m).
#   python3 rs5like.py IDX d c2 tl [rows|cols|both] [export]
import sys, json
import rlist, rtree, rhyp
idx, d, c2, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); mode = sys.argv[5] if len(sys.argv) > 5 else 'both'
e = rlist.load()[idx]; S = e['S']; m = e['miss'][0]; others = [g for g in range(6) if g not in (m, d, c2)]
hyps = rhyp.order(S, m, [d, c2], others, rows=mode in ('both', 'rows'), cols=mode in ('both', 'cols'))
tag = 'r%d_s5_%d%d_%s' % (idx, d, c2, mode)
rec, I = rtree.run(S, (d, d), c2, rtree.l2_default(S, (d, d), c2, 'hand'), hyps, tl, tag, export=('certs/%s.json' % tag) if 'export' in sys.argv else None, verbose=200)
rec.pop('l2'); rec['hyps'] = rhyp.spec(hyps); print(json.dumps(rec), flush=True)
