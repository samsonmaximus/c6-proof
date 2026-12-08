#!/usr/bin/env python3
"""Check ./rc6 against brute force: count rainbow 6-cycles of a random 6-colouring of K_n by enumerating
all 6-cycles.  Usage: python3 bruteforce_test.py SEED N   (N = 10 takes a few seconds)."""
import random, itertools, sys, subprocess
random.seed(int(sys.argv[1])); n=int(sys.argv[2])
col=[[-1]*n for _ in range(n)]
for i in range(n):
    for j in range(i+1,n): col[i][j]=col[j][i]=random.randrange(6)
cnt=0
for cyc in itertools.permutations(range(n),6):
    if cyc[0]!=min(cyc) or cyc[1]>cyc[5]: continue
    cs={col[cyc[t]][cyc[(t+1)%6]] for t in range(6)}
    if len(cs)==6: cnt+=1
inp="%d\n"%n+"\n".join(" ".join(map(str,r)) for r in col)
out=subprocess.run(["./rc6","count"],input=inp,capture_output=True,text=True).stdout
print("brute",cnt,"|",out.split("rainbow_C6=")[1].split()[0])
