# rscanreg.py (L-QR round 2): inside the region H_diag(d,c2) (+ extra hypotheses), run EVERY hand tree T(a,b), a != b diagonal colours.
#   Any tree is a legal configuration for any D; the hypotheses only restrict D.  A tree that is INFEASIBLE under H_diag(d,c2) closes the region.
#   python3 rscanreg.py IDX d c2 cap ['extra hyps'] [export]      -> scratch scanreg.jsonl
import sys, json, itertools
import rlist, rtree, rsum
idx, d, c2, cap = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); xh = sys.argv[5] if len(sys.argv) > 5 and sys.argv[5] not in ('export', 'first') and not sys.argv[5].startswith('trees=') else '-'
e = rlist.load('all')[idx]; S = e['S']; m = e['miss'][0] if len(e['miss']) == 1 else None
hyps = rsum.instance(S, m, d, c2, 'hand', 'diag')[3] + rtree.parse_hyps(xh, S); diag = [c for c in range(6) if (c, c) in S]
trees = next(([(int(t[0]), int(t[1])) for t in x[6:].split(',')] for x in sys.argv if x.startswith('trees=')), list(itertools.permutations(diag, 2)))   # trees=13,31: only these, in this order
for a, b in trees:
    L2 = rtree.l2_default(S, (a, a), b, 'hand'); tag = 'r%d_reg%d%d_T%d%d%s' % (idx, d, c2, a, b, ('_' + xh.replace('<=', 'le').replace(';', '_')) if xh != '-' else '')
    try: rec, I = rtree.run(S, (a, a), b, L2, hyps, cap, tag, export=('certs/%s.json' % tag) if 'export' in sys.argv else None, log=None)
    except Exception as ex: rec = dict(result='ERROR ' + repr(ex)[:80], sec=0, cuts=0)
    out = dict(idx=idx, region=[d, c2], xh=xh, tree=[a, b], result=rec['result'], sec=rec['sec'], cuts=rec['cuts'], D=rec.get('D'), active=len(rec.get('active', [])) if rec['result'] == 'FEASIBLE' else None, cert=rec.get('cert'))
    open(rtree.SCR + 'scanreg.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out)[:200], flush=True)
    if rec['result'] == 'INFEASIBLE' and 'first' in sys.argv: break
