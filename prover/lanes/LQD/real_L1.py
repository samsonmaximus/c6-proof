# real_L1.py (L-QD): realise FEASIBLE depth-1 answers of the class (b) sample as explicit words and brute-force check them.
#   python3 real_L1.py idx [idx ...]
import sys, json, time
import gen, realise, wcheck
L = json.load(open('classb_sample200.json'))
for i in map(int, sys.argv[1:]):
    S = gen.Sof(L[i]['mask']); rec, I = gen.run(S, 'L1', 120, tag='classb_%d' % i)
    if rec['result'] != 'FEASIBLE': print(i, rec['result']); continue
    m = I.model; ok = False
    for k in (4, 6, 8, 12, 16, 24, 36, 48, 72):
        t0 = time.time(); mu = realise.solve_int(I, m, k, tlim=60)
        if mu is None: continue
        W = realise.words_of(I, mu, k); path = 'words/classb_%d_L1_N%d.json' % (i, 6 * k)
        realise.dump(I, W, path, dict(note='class (b) sample %d, design L1 (one word per coverage cell), FEASIBLE answer realised' % i)); rep = wcheck.check(json.load(open(path)))
        print(json.dumps(dict(idx=i, cells=len(S), words=len(W), path=path, check=rep)), flush=True); ok = True; break
    if not ok: print(json.dumps(dict(idx=i, realised=False)), flush=True)
