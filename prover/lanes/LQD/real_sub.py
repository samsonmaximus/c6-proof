# real_sub.py (L-QD): realise a feasible star subtree at fixed D as explicit words and brute-force check them.
#   python3 real_sub.py d c2 n1,..,n5 [mult list]
import sys, json, time
import dq, stard, realise, wcheck
d, c2 = int(sys.argv[1]), int(sys.argv[2]); n = tuple(map(int, sys.argv[3].split(','))); mults = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [1, 2, 3, 4]
I = stard.sub(d, c2, n); res, it = I.run(tlimit=500); print(res, it, flush=True); assert res == 'FEASIBLE'
m = I.model; print('active', [I.nodes[x]['req'] for x in m['act'] if I.nodes[x]['trig']], 'guards true', m['Gt'])
for mu_ in mults:
    k = sum(n) * mu_; Dfix = []
    for (a, b) in I.S: Dfix.append(n[max(a, b) - 1] * mu_ if a != b else k - n[a - 1] * mu_)
    t0 = time.time(); mu = realise.solve_int(I, m, k, Dfix=Dfix, tlim=200); print('k', k, 'N', 6 * k, 'int solution', mu is not None, round(time.time() - t0, 1), flush=True)
    if mu is None: continue
    W = realise.words_of(I, mu, k); path = 'words/sub_%d%d_%s_N%d.json' % (d, c2, ''.join(map(str, n)), 6 * k)
    realise.dump(I, W, path, dict(note='star subtree d=%d c2=%d n=%s' % (d, c2, n))); rep = wcheck.check(json.load(open(path))); print(path, rep); break
