# probe1.py n1,n2,n3,n4 tot g c h design [q] : max eps for one instance at fixed D (S4c)
import sys, json, time, s4c, tri
n = tuple(map(int, sys.argv[1].split(','))); tot = int(sys.argv[2]); g, c, h = map(int, sys.argv[3:6]); design = sys.argv[6]; q = int(sys.argv[7]) if len(sys.argv) > 7 else 32
tl = float(sys.argv[8]) if len(sys.argv) > 8 else 120
D = s4c.Dof(n, tot); hyps = tri.fixD(s4c.S4C, D, tot); t0 = time.time()
e, st, cache = tri.max_eps(s4c.S4C, hyps, (g, g), c, [(h, h)], h, design, q, tl)
print(json.dumps(dict(n=n, g=g, c=c, h=h, design=design, emax=e, status=st, cache={str(k): v for k, v in sorted(cache.items())}, sec=round(time.time() - t0, 1))))
