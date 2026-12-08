# linkw.py DESIGN LO HI g c h [q] [tl]: minimal infeasible weight (grid 1/q) of the link (A_g covered in c) -> A_h on the S4c region R(lo,hi), D free
import sys, json, time, tri, s4c_cover
from s4c import S4C
design = sys.argv[1]; lo, hi, g, c, h = map(int, sys.argv[2:7]); q = int(sys.argv[7]) if len(sys.argv) > 7 else 20; tl = float(sys.argv[8]) if len(sys.argv) > 8 else 300
t0 = time.time(); e, st, cache = tri.max_eps(S4C, s4c_cover.region(lo, hi), (g, g), c, [(h, h)], h, design, q, tl)
print(json.dumps(dict(design=design, lo=lo, hi=hi, link=(g, c, h), q=q, emax=e, status=st, kill=(None if st in ('full', 'unknown') else int(round(e * q)) + 1), cache={str(k): v for k, v in sorted(cache.items())}, sec=round(time.time() - t0, 1))), flush=True)
