#!/usr/bin/env python3
"""pc_pack.py (lead): pack the state of the PC runs for pushing.   python3 pc_pack.py OUTDIR [LETTERS]
For every run ep<slot>_<k> whose slot letter is in LETTERS (default CDEFGHIJKLMNZ) writes OUTDIR/<tag>/pool.pkl.gz and
OUTDIR/<tag>/status.npz (key 'status'), only if missing or older than the source.  Sizes: about 0.1 to 1 MB per run."""
import sys, os, glob, gzip, shutil, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); out = sys.argv[1]; letters = sys.argv[2] if len(sys.argv) > 2 else 'CDEFGHIJKLMNZ'
n = 0
for d in sorted(glob.glob(os.path.join(here, 'state_ep*'))):
    tag = os.path.basename(d)[6:]
    if tag[2] not in letters: continue
    p, s = os.path.join(d, 'pool.pkl'), os.path.join(d, 'status.npy')
    if not (os.path.exists(p) and os.path.exists(s)): continue
    o = os.path.join(out, tag); os.makedirs(o, exist_ok=True)
    pg, sz = os.path.join(o, 'pool.pkl.gz'), os.path.join(o, 'status.npz')
    if not os.path.exists(pg) or os.path.getmtime(pg) < os.path.getmtime(p):
        with open(p, 'rb') as f, gzip.open(pg + '.tmp', 'wb') as g: shutil.copyfileobj(f, g)
        os.replace(pg + '.tmp', pg); n += 1
    if not os.path.exists(sz) or os.path.getmtime(sz) < os.path.getmtime(s):
        np.savez_compressed(sz + '.tmp.npz', status=np.load(s)); os.replace(sz + '.tmp.npz', sz)
print('packed', n, 'runs into', out)
