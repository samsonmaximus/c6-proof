# rgrowsum.py (L-QR): growth loop started from the instance T(d,c2) of the two-smallest-sums scheme (same hypotheses).
#   python3 rgrowsum.py IDX d c2 tl [mode=out|all] [extra=d,c2;d,c2 ...] [scheme=diag] [xh='spec'] [reg=a,b] [resume] [quiet]
#   (extra: more level-1 trees T(d',c2') in the same instance;  reg=a,b: hypotheses H_diag(a,b) instead of H_diag(d,c2))
import sys, json
import rlist, rtree, rsum, rgrow
idx, d, c2, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); mode = 'out'; extra = []
for a in sys.argv[5:]:
    if a.startswith('mode='): mode = a[5:]
    if a.startswith('extra='): extra = [tuple(map(int, x.split(','))) for x in a[6:].split(';')]
e = rlist.load('all')[idx]; S = e['S']; m = e['miss'][0] if len(e['miss']) == 1 else None; scheme = 'diag' if 'scheme=diag' in sys.argv else 'sum'; cell, c, L2, hyps = rsum.instance(S, m, d, c2, 'hand', scheme)
xh = ''
for a in sys.argv[5:]:
    if a.startswith('xh='): xh = a[3:]
reg = next((tuple(map(int, a[4:].split(','))) for a in sys.argv[5:] if a.startswith('reg=')), None)     # round 2: reg=a,b -> the hypotheses are H_diag(a,b), the tree stays T(d,c2)
if reg: hyps = rsum.instance(S, m, reg[0], reg[1], 'hand', scheme)[3]
if xh: hyps = hyps + rtree.parse_hyps(xh, S)
l1 = [(cell, c)]; l2 = {0: L2}
for (d2, c22) in extra:
    l1.append(((d2, d2), c22)); l2[len(l1) - 1] = rtree.l2_default(S, (d2, d2), c22, 'hand')
tag = 'r%d_%s_grow_%d%d_%s%s%s' % (idx, scheme, d, c2, mode, ''.join('_x%d%d' % x for x in extra), ('_' + xh.replace('<=', 'le').replace(';', '_').replace('+', 'p')) if xh else '')
if reg: tag += '_reg%d%d' % reg
rounds = 8
for a in sys.argv[5:]:
    if a.startswith("rounds="): rounds = int(a[7:])
res, rec = rgrow.grow(S, l1, hyps, tl, tag, l2=l2, mode=mode, rounds=rounds, state=(rtree.SCR + tag + '.state') if 'resume' in sys.argv else None, verbose=('quiet' not in sys.argv), export='certs/%s.json' % tag)
rec['idx'] = idx; rec['d'] = d; rec['c2'] = c2; rec['scheme'] = scheme if not xh else scheme + '+split'; rec['xh'] = xh; rec['hyps'] = [[[[list(k), v] for k, v in co.items()], ka] for co, ka in hyps]; rec['mode'] = mode; rec.setdefault('rounds', []); rec['orbit'] = [list(p) for P, orb in rsum.pair_orbits(S, m, scheme) for p in orb if tuple(sorted(reg or (d, c2))) in orb]; rec['sec'] = rec['rounds'][-1]['sec'] if rec['rounds'] else 0; rec['hyps'] = [[[[list(k), v] for k, v in co.items()], ka] for co, ka in hyps]
if reg: rec['region'] = list(reg); rec['round'] = 2
open(rtree.SCR + 'grow.jsonl', 'a').write(json.dumps(rec) + '\n')
if rec['result'] == 'INFEASIBLE' and rec.get('cert'): open(rtree.SCR + 'growx.jsonl', 'a').write(json.dumps(rec) + '\n')
print(json.dumps({k: v for k, v in rec.items() if k not in ('l2', 'types', 'hyps')})[:1500])
