# Copied unchanged from prover/lanes/LQA/lrat_pack.py (md5 4c0e73d9e0e3b846009527daa9c40ea2); this line is the only addition.
#!/usr/bin/env python3
"""lrat_pack.py (L-QA): post-process a text LRAT proof of drat-trim -L for Lean's checker.

  python3 lrat_pack.py NCLAUSES IN.lrat PREFIX

Writes
  PREFIX.r.lrat   renumbered text LRAT with the deletion lines (as lean/scripts/lrat_renumber.py: added clauses get
                  the identifiers NCLAUSES+1, NCLAUSES+2, ... in order; Lean core's checker
                  Std.Tactic.BVDecide.LRAT stores an added clause at the next free index)
  PREFIX.n.lrat   the same without deletion lines (deletions only free memory; drat-trim's first line deletes every
                  clause outside the core and is about 7 bytes per input clause)
  PREFIX.n.blrat  PREFIX.n.lrat in the binary LRAT format read by Std.Tactic.BVDecide.LRAT.Parser.Binary
                  ('a' id lits 0 hints 0, every number a 7-bit varint of 2|x| + [x < 0])
Untrusted preprocessing: the outputs are checked by a checker (lrat-check here; Lean's checker in the end).
Prints one JSON line with sizes and the number of RAT steps (a step with a negative hint).
"""
import sys, json, os
n = int(sys.argv[1]); fin = sys.argv[2]; pre = sys.argv[3]
ren = {}; nxt = n + 1
def R(i): return i if i <= n else ren[i]
def enc(x, buf):
    u = 2 * abs(x) + (1 if x < 0 else 0)
    while True:
        b = u & 127; u >>= 7
        if u: buf.append(b | 128)
        else: buf.append(b); break
fr = open(pre + '.r.lrat', 'w'); fn = open(pre + '.n.lrat', 'w'); fb = open(pre + '.n.blrat', 'wb')
na = nd = nrat = 0
for line in open(fin):
    t = line.split()
    if not t or t[0] == 'c': continue
    if t[1] == 'd':
        ids = [R(int(x)) for x in t[2:-1] if int(x) <= n or int(x) in ren]
        if ids:
            fr.write('%d d %s 0\n' % (nxt - 1, ' '.join(map(str, ids)))); nd += 1
        continue
    i = int(t[0]); z = t.index('0', 1)
    lits = [int(x) for x in t[1:z]]; hints = [int(h) for h in t[z + 1:-1]]
    assert t[-1] == '0'
    if any(h < 0 for h in hints): nrat += 1
    hs = [(R(h) if h > 0 else -R(-h)) for h in hints]
    ren[i] = nxt
    s = ' '.join([str(nxt)] + [str(l) for l in lits] + ['0'] + [str(h) for h in hs] + ['0']) + '\n'
    fr.write(s); fn.write(s)
    buf = bytearray(b'a'); enc(nxt, buf)
    for l in lits: enc(l, buf)
    buf.append(0)
    for h in hs: enc(h, buf)
    buf.append(0); fb.write(buf)
    nxt += 1; na += 1
fr.close(); fn.close(); fb.close()
print(json.dumps(dict(added=na, deletes=nd, rat_steps=nrat, r_bytes=os.path.getsize(pre + '.r.lrat'),
                      n_bytes=os.path.getsize(pre + '.n.lrat'), nb_bytes=os.path.getsize(pre + '.n.blrat'))))
