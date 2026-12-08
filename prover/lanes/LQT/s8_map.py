# s8_map.py a,b,c,T cap [mode]: at FIXED D, for every level-1 choice (cell, colour): plain one-word instance, then growth.  Resumable (s8_map.jsonl).
import sys, json, time, os, s8, grow
a, b, c, T = map(int, sys.argv[1].split(',')); cap = float(sys.argv[2]); mode = sys.argv[3] if len(sys.argv) > 3 else 'out'; hy = s8.fix(a, b, c, T)
done = set()
if os.path.exists('s8_map.jsonl'):
    for l in open('s8_map.jsonl'):
        r = json.loads(l)
        if r['D'] == [a, b, c, T] and r['mode'] == mode and r['cap'] >= cap: done.add((tuple(r['cell']), r['c']))
for cell in s8.S8:
    for col in range(6):
        if col in cell or (cell, col) in done: continue
        t0 = time.time(); res, rec = grow.grow(s8.S8, [(cell, col)], hy, cap, mode=mode)
        r = dict(D=[a, b, c, T], mode=mode, cap=cap, cell=list(cell), c=col, result=res, rounds=[(x['nodes'], x['result']) for x in rec['rounds']], sec=round(time.time() - t0, 1))
        open('s8_map.jsonl', 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), flush=True)
