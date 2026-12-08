# rval.py (L-QR): word-level validation batch for verified certificates (rwl.py).
#   For each certificate: the smallest k >= 5 for which an integer D with support S and the hypotheses exists, then D's at
#   k0, k0+1, k0+2 and at two larger sizes; every instance must be UNSAT at word level (any SAT model is brute-force checked and reported).
#   python3 rval.py cert.json [per_k=2] [timeout=120] [bigk=12,16]
import sys, json, os, random
import rwl
cert = sys.argv[1]; per = int(sys.argv[2]) if len(sys.argv) > 2 else 2; tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 120
big = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [12, 16]
J = __import__('rcert').load(cert); rng = random.Random(7); k0 = None
for k in range(5, 40):
    if rwl.sample_D(J, k, rng, tries=3): k0 = k; break
ks = [k0, k0 + 1, k0 + 2] + [k for k in big if k > k0 + 2]; out = []
for k in ks:
    seen = set()
    for _ in range(per * 3):
        D = rwl.sample_D(J, k, rng, tries=3)
        if not D or str(D) in seen: continue
        seen.add(str(D)); res, words, rec = rwl.solve(J, D, tmo, tag='rval')
        rec.update(cert=os.path.basename(cert), k=k, D=[','.join(map(str, r)) for r in D], result=res)
        if res == 'SAT':
            bad, exists = rwl.check_words(J, words); rec['bruteforce'] = 'OK' if not bad else bad[:5]; rec['words'] = [''.join(map(str, w)) for w in words]
        open(rwl.SCR + '/rval.jsonl', 'a').write(json.dumps(rec) + '\n'); out.append((k, res, rec['sec']))
        if len(seen) >= per: break
print(os.path.basename(cert), 'k0 =', k0, out, flush=True)
