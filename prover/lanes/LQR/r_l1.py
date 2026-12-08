# r_l1.py (L-QR): first pass, the generic depth-1 coupled designs of gen.py on the 32 supports.
#   python3 r_l1.py DESIGN cap OUT.jsonl [idx,idx,...]
import sys, json, os, time
import rlist, gen
design, cap, out = sys.argv[1], float(sys.argv[2]), sys.argv[3]
L = rlist.load(); ids = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else sorted(L)
done = {(r['idx'], r['design']) for r in map(json.loads, open(out))} if os.path.exists(out) else set()
for i in ids:
    if (i, design) in done: continue
    try: rec, I = gen.run(L[i]['S'], design, cap, tag='res_%d' % i, export='certs/res%d_%s.json' % (i, design))
    except Exception as e: rec = dict(result='ERROR', err=repr(e)[:300], design=design)
    rec.update(idx=i, s=L[i]['s']); open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec)[:400], flush=True)
