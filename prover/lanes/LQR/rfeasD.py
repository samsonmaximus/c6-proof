# rfeasD.py (L-QR): turn a feasible D of the engine (floats, lam = 1) into an integer matrix (common denominator <= maxden).
import sys, json
from fractions import Fraction as Fr
from math import gcd
def intD(Dd, maxden=400):
    fr = {k: Fr(v).limit_denominator(maxden) for k, v in Dd.items()}; L = 1
    for v in fr.values(): L = L * v.denominator // gcd(L, v.denominator)
    D = [[0] * 6 for _ in range(6)]
    for k, v in fr.items(): D[int(k[0])][int(k[1])] = int(v * L)
    ks = {sum(r) for r in D} | {sum(D[a][b] for a in range(6)) for b in range(6)}
    return D, L, len(ks) == 1
if __name__ == '__main__':
    for l in open(sys.argv[1]):
        r = json.loads(l)
        if r.get('result') == 'FEASIBLE' and (len(sys.argv) < 3 or sys.argv[2] in r['tag']):
            D, L, ok = intD(r['D']); print(r['tag'], 'k =', L, 'balanced' if ok else 'NOT balanced', json.dumps(D, separators=(',', ':')))
