#!/bin/sh
# Reruns the checks of Section 12.4 except the long annealing runs (see README.md).
set -e
cd "$(dirname "$0")"
cc -O2 -o rc6 rc6.c -lm
mkdir -p out
for s in 1 2 3; do python3 bruteforce_test.py $s 10; done | tee out/bruteforce.log
for d in 2 3 4 5 6; do python3 nearsplit.py $d | ./rc6 count "near-split d=$d"; done | tee out/nearsplit.log
for n in 13 25 37 49; do for s in 1 2 3; do ./rc6 random $n $s $((20*n*n)) | ./rc6 count "random-balanced seed=$s"; done; done | tee out/random.log
python3 sc_orbits.py | tee out/sc_orbits.log
python3 hand_example.py | tee out/hand_example.log
# Annealing (slower; n = 13 takes about a minute per run, n = 25 about seven minutes):
#   ./rc6 anneal 13 3 300000 > out/anneal13_s3.txt && ./rc6 count annealed < out/anneal13_s3.txt
#   ./rc6 anneal 37 1 12000 > out/anneal37_s1.txt   (about twelve minutes; not long enough to settle)
