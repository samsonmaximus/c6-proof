#!/bin/bash
cd /home/user/erdos811-workspace/prover/lanes/LQT
S=/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt
run() { timeout $(( $1 + 400 )) nice -n 10 python3 fam_sets.py $1 F "$2" "$3" >> $S/grid.log 2>&1; }
: > $S/grid_markers.log
for st in 'C*,P*1,A1*1,A2*1' 'C*,P*1,A1*1,A2*1,A3*1,A4*1' 'C*,A1*1,A2*1,A3*1,A4*1' 'C*,A1*2,A2*1'; do run 200 "$st" '1;1,1,1,1'; done
echo A_done >> $S/grid_markers.log
run 300 'C*,P*2,A1*1' '2;1,1,1,1'; run 300 'C*,P*2,A1*1' '1;2,1,1,1'; run 300 'C*,P*2,A2*1' '1;2,1,1,1'; run 300 'C*,P*2,A1*1' '1;1,1,1,2'; run 300 'C*,P*2,A4*1' '1;1,1,1,2'
echo B_done >> $S/grid_markers.log
run 500 'C*,P*2,A1*1' '1;1,2,2,2'; run 500 'C*,P*2,A1*2' '1;1,2,2,2'
echo C_done >> $S/grid_markers.log
run 700 'C*,P*3,A1*2' '1;2,2,2,2'
echo D_done >> $S/grid_markers.log
run 500 'C*,P*2,A1*2' '1;1,2,2,3'; run 700 'C*,P*2,A1*3' '1;2,2,2,2'; run 500 'C*,P*2,A1*1' '3;1,1,1,1'
echo E_done >> $S/grid_markers.log
run 700 'C*,P*2,A1*2' '2;2,2,2,2'; run 900 'C*,P*3,A1*3' '2;2,2,2,2'
echo F_done >> $S/grid_markers.log
