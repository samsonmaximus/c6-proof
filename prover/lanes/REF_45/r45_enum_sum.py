# r45_enum_sum.py (REF_45): orbit and labelled counts from the histograms of r45_enum (exact rationals).
import json
from fractions import Fraction as Fr
out = {}
for kind in ('HA', 'HL'):
    cls = Fr(0); lab = Fr(0); parts = {}
    for base, stabbase, ntype in ((33, 36, 40), (6, 12, 120)):
        c = Fr(0); l = Fr(0); n = 0
        for line in open('enum_%d.out' % base):
            w = line.split()
            if w and w[0] == kind:
                k, s, cnt = int(w[2]), int(w[3]), int(w[4]); assert 1440 % s == 0 and k >= 1
                c += Fr(cnt * s, stabbase * k); l += Fr(cnt * ntype, k); n += cnt
        parts[base] = dict(supports=n, classes=str(c), labelled=str(l)); cls += c; lab += l
    out[kind] = dict(classes=str(cls), labelled=str(lab), parts=parts)
    print(kind, 'classes', cls, 'labelled', lab, parts)
json.dump(out, open('enum_sum.json', 'w'), indent=1)
