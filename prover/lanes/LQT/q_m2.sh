#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
python3 ns_m.py 15 80 diag 0,1/5,2/5,3/5,4/5,1 47650 49934 54549 55976 55977 55979 250988
R8='11.111/111.../.11.../1..1../1...1./1....1'; R7='1..111/.11.../.11.../1..1../1...1./1....1'
for P in 1,2 2,3 3,4; do timeout 400 nice -n 10 python3 nscheme2.py c2868 "$R8" 20 mode=full regions sym trees=none,ac first budget=240 only=$P | grep -E "CLOSING|already" | cut -c1-200; done
for P in 1,2 1,3 3,4; do timeout 400 nice -n 10 python3 nscheme2.py c2867 "$R7" 20 mode=full regions sym trees=none,ac first budget=240 only=$P | grep -E "CLOSING|already" | cut -c1-200; done
echo m2_done
