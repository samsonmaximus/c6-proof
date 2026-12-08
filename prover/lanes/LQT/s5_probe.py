# s5_probe.py: pure 5-leaf star (centre absent), symmetric D (n_l = lam/5), design 'sub': max eps of the three link types (grid 1/16)
import json, time, dq, tri
S = dq.star_S((1, 2, 3, 4, 5), False); D = {}
for l in range(1, 6): D[(0, l)] = D[(l, 0)] = 1; D[(l, l)] = 4
hy = tri.fixD(S, D, 5)
for (g, c, h) in ((1, 0, 2), (1, 2, 3), (1, 0, 3)):
    for design in ('one', 'sub'):
        t0 = time.time(); e, st, cache = tri.max_eps(S, hy, (g, g), c, [(h, h)], h, design, 16, 200)
        r = dict(support='S5', D='symmetric', link=(g, c, h), design=design, emax=e, status=st, sec=round(time.time() - t0, 1)); print(json.dumps(r), flush=True); open('s5_probe.jsonl', 'a').write(json.dumps(r) + '\n')
