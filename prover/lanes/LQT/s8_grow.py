# s8_grow.py TAG d c2 tl mode EXTRA...: growth run on support 8.  Level 1: p covers a (d,d)-row in colour c2, level 2 round 0 = 'hand' default
#   (types (g,g,g), g a diagonal colour outside {d,c2}, c3 outside {d,c2,g}).  Hypotheses: REGION = X | Y | Z | none, plus EXTRA 'ka*a+kb*b+kc*c>=K'.
#   X: D33 >= D11 and D22 >= D00   (b <= a+c and a <= b+c)      Y: D11 >= D33  (a+c <= b)      Z: D00 >= D22  (b+c <= a)
import sys, json, time, s8, grow
tag = sys.argv[1]; d, c2 = int(sys.argv[2]), int(sys.argv[3]); tl = float(sys.argv[4]); mode = sys.argv[5]; region = sys.argv[6]; extra = sys.argv[7:]
REG = {'X': [({(3, 3): 1, (1, 1): -1}, 0), ({(2, 2): 1, (0, 0): -1}, 0)], 'Y': [({(1, 1): 1, (3, 3): -1}, 0)], 'Z': [({(0, 0): 1, (2, 2): -1}, 0)], 'none': []}
hy = REG[region] + s8.abc(extra)
base = [g for g in range(6) if g not in (d, c2)]; l2 = [((g, g, g), c3) for g in base for c3 in base if c3 != g]
t0 = time.time(); res, rec = grow.grow(s8.S8, [((d, d), c2)], hy, tl, tag=tag, l2={0: l2}, mode=mode, export='certs/%s.json' % tag, verbose=True)
out = dict(tag=tag, d=d, c2=c2, region=region, extra=extra, mode=mode, result=res, rounds=[(x['nodes'], x['result'], x['sec'], x.get('D')) for x in rec['rounds']], cert=rec.get('cert'), sec=round(time.time() - t0, 1))
open('s8_grow.jsonl', 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
