#!/bin/bash
# thresholded dichotomy (nscheme3.py), k = 2 then k = 3, hypothesis-free with the WLOG order, on the 19 open classes
cd /home/user/erdos811-workspace/prover/lanes/LQT
for k in 2 3; do
python3 - "$k" <<'P'
import json, subprocess, sys
k = sys.argv[1]; T = {t['cls']: t for t in json.load(open('targets.json'))}
for c in [2867, 2868, 5103, 5104, 5405, 8493, 8494, 47638, 47639, 47640, 47645, 47647, 47650, 49934, 54549, 55976, 55977, 55979, 250988]:
    p = subprocess.run(['timeout', '400', 'nice', '-n', '10', 'python3', 'nscheme3.py', 'c%d' % c, T[c]['rows'], '20', k, 'sym', 'trees=none,ac', 'budget=240'], capture_output=True, text=True)
    lines = p.stdout.splitlines(); print(k, c, '|', (lines[0][-40:] if lines else ''), '|', (lines[-1][:200] if lines else p.stderr[-300:]), flush=True)
P
done
echo ns3_done
