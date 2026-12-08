# rgrow3.py (L-QR round 3): growth (rgrow.py) from a first word inside a region, for any support of rlist.load('x').
#   python3 rgrow3.py IDX REGION 'ab>c[/X]'|L1 TL [xh='..'] [mode=out|all] [rounds=R] [resume] [maxnew=M]
#   REGION and the first-word syntax as in rscan3.py.  Each round adds conditional words for the (u,v,p)-types present in the LP solution.
#   The certified object is the final instance alone.  Log: scratch scan3.jsonl (same record format as rscan3.py, with 'grown' = node count history).
import sys, json, os, time
import rlist, rtree, rsum, rgrow
idx = int(sys.argv[1]); region = sys.argv[2]; spec = sys.argv[3]; tl = float(sys.argv[4]); opt = sys.argv[5:]
def val(k, dflt=None): return next((a[len(k) + 1:] for a in opt if a.startswith(k + '=')), dflt)
e = rlist.load('x')[idx]; S = e['S']; xh = val('xh', '-'); mode = val('mode', 'out'); rounds = int(val('rounds', '8')); maxnew = int(val('maxnew', '200'))
if region == 'free': hyps = []
elif region.startswith('ord:'):
    o = [int(x) for x in region[4:]]; hyps = [({(o[i], o[i]): 1, (o[i + 1], o[i + 1]): -1}, 0) for i in range(len(o) - 1)]
else:
    sch, pr = region.split(':'); d, c2 = map(int, pr.split(',')); hyps = rsum.instance(S, None, d, c2, 'hand', sch)[3]
hyps = hyps + rtree.parse_hyps(xh, S); first = []
if spec == 'L1': first = [(a, b, c, None) for (a, b) in sorted(S) for c in range(6) if c not in (a, b)]          # every first word, no conditional word to start with
for w in ([] if spec == 'L1' else spec.split('+')):
    w, _, x = w.partition('/'); ab, c = w.split('>'); a, b, c = int(ab[0]), int(ab[1]), int(c); first.append((a, b, c, tuple(sorted(int(t) for t in x)) if x else tuple(sorted({a, b, c}))))
l1 = [((a, b), c) for a, b, c, X in first]
l2 = {i: ([] if X is None else [((g, g, g), c3) for g in range(6) if g not in X and (g, g) in S for c3 in range(6) if c3 not in X and c3 != g]) for i, (a, b, c, X) in enumerate(first)}
rtag = region.replace(':', '').replace(',', '') + (('_' + xh.replace('<=', 'le').replace(';', '_').replace('+', 'p')) if xh != '-' else '')
tag = 'b%d_%s_grow_%s_%s' % (idx, rtag, 'L1' if spec == 'L1' else '+'.join('%d%dc%d%s' % (a, b, c, '' if X == tuple(sorted({a, b, c})) else 'x' + ''.join(map(str, X))) for a, b, c, X in first), mode)
t0 = time.time(); res, rec = rgrow.grow(S, l1, hyps, tl, tag, l2=l2, mode=mode, rounds=rounds, state=(rtree.SCR + 's3/' + tag + '.state') if 'resume' in opt else None, verbose=False, export='certs/%s.json' % tag, maxnew=maxnew)
hist = rec.get('rounds', []); last = hist[-1] if hist else {}
out = dict(tag=tag, idx=idx, region=region, xh=xh, first=[[a, b, c, list(X) if X is not None else None] for a, b, c, X in first], nodes=last.get('nodes'), result=rec['result'], sec=round(time.time() - t0, 1), total_sec=round(sum(h['sec'] for h in hist if h['result'] in ('UNKNOWN',)) + (last.get('sec', 0) if last.get('result') != 'UNKNOWN' else 0), 1),
           cuts=last.get('cuts'), unverified=last.get('unverified'), grown=[[h['round'], h['nodes'], h['result'], h['sec']] for h in hist], mode=mode)
fe = [h for h in hist if h.get('D')]
if fe: out['lastD'] = fe[-1]['D']
if rec['result'] == 'RESISTS': out['D'] = rec['D']
if rec.get('cert'): out['cert'] = rec['cert']
open(rtree.SCR + 'scan3.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('D', 'lastD')})[:400], flush=True)
