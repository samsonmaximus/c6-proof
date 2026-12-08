# qadd.py (L-QR round 2): add a job to queue3.txt.   python3 qadd.py next|end 'command'   (next = right after the running job)
import sys
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/'
L = [l for l in open('queue3.txt').read().split('\n') if l.strip()]; pos = int(open(SCR + 'queue3.pos').read())
i = min(len(L), pos + 1) if sys.argv[1] == 'next' else len(L)
for k, cmd in enumerate(sys.argv[2:]): L.insert(i + k, cmd)
open('queue3.txt', 'w').write('\n'.join(L) + '\n')
for k, l in enumerate(L[pos:], pos): print(k, '*' if k == pos else ' ', l[:110])
