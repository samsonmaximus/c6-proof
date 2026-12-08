#!/bin/bash
# prof.sh: fixed-D profile tests of the subtree (d,c2) = (1,2); args: list of profiles
cd /home/user/erdos811-workspace/prover/lanes/LQD
for p in "$@"; do nice -n 10 timeout 600 python3 stard.py 1 2 $p 500 | tail -1; done
