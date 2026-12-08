#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
run() { timeout $(( $1 + 400 )) nice -n 10 python3 fam_sets.py $1 F "$2" "$3" >> $S/grid.log 2>&1; }
: > $S/grid_markers.log
for st in 'C*,P*2,A1*1' 'C*,P*1,A1*2' 'C*,P*2' 'C*,A1*2' 'P*2,A1*2' 'C*,P*5,A1*1' 'C*,P*1,A1*4' 'C*,P*5' 'C*,A1*4' 'P*,A1*' 'C*,P*2,A1*1,A2*1' 'C*,A1*2,A2*2'; do run 200 "$st" '1;1,1,1,1'; done
echo n30_done >> $S/grid_markers.log
run 500 'C*,P*2,A1*2' '1;1,2,2,3'
run 500 'C*,P*2,A1*2' '1;1,1,1,5'
run 500 'C*,P*2,A1*2' '1;1,2,2,2'
echo law1_done >> $S/grid_markers.log
run 500 'C*,P*2,A4*2' '1;1,2,2,3'
run 500 'C*,P*2,A2*2' '1;1,2,2,2'
run 600 'C*,P*3,A1*2' '1;2,2,2,2'
run 600 'C*,P*2,A1*3' '1;2,2,2,2'
run 500 'C*,P*2,A1*2' '3;1,1,1,1'
echo law2_done >> $S/grid_markers.log
