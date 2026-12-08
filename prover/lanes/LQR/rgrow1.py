# rgrow1.py (L-QR): growth loop from an arbitrary level-1 cell (or several), with explicit hypotheses.
#   python3 rgrow1.py IDX 'a,b,c[;a,b,c...]' HYPSPEC tl [mode=out|all] [rounds=R] [l2=hand|none]
import sys, json, time
import rlist, rtree, rgrow
idx = int(sys.argv[1]); cells = [tuple(map(int, x.split(','))) for x in sys.argv[2].split(';')]; tl = float(sys.argv[4]); mode = 'out'; rounds = 8; l2m = 'none'
for a in sys.argv[5:]:
    if a.startswith('mode='): mode = a[5:]
    if a.startswith('rounds='): rounds = int(a[7:])
    if a.startswith('l2='): l2m = a[3:]
e = rlist.load('all')[idx]; S = e['S']; hyps = rtree.parse_hyps(sys.argv[3], S)
l1 = [((a, b), c) for a, b, c in cells]; l2 = {i: rtree.l2_default(S, cell, c, l2m) for i, (cell, c) in enumerate(l1)}
tag = 'r%d_g1_%s_%s_%s' % (idx, '_'.join('%d%d%d' % x for x in cells), sys.argv[3].replace('<=', 'le').replace(';', '_').replace('+', 'p').replace('-', 'free'), mode)
t0 = time.time(); res, rec = rgrow.grow(S, l1, hyps, tl, tag, l2=l2, mode=mode, rounds=rounds, export='certs/%s.json' % tag)
rec.update(idx=idx, cells=cells, hypspec=sys.argv[3], mode=mode, sec=round(time.time() - t0, 1)); rec['hyps'] = [[[[list(k), v] for k, v in co.items()], ka] for co, ka in hyps]
open(rtree.SCR + 'grow1.jsonl', 'a').write(json.dumps(rec) + '\n'); print(json.dumps({k: v for k, v in rec.items() if k not in ('l2', 'types', 'hyps', 'l1')})[:1200])
