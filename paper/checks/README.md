# Checks a reader can rerun

Companion scripts for Section 12.4 ("Experiments a reader can rerun") of
`paper/rainbow-hexagons.tex`. None of them is used in the proof. They test the statements on examples and let a
reader check a few of the computer claims without trusting the authors.

Requirements: a C compiler and Python 3 (standard library only). The certificate check also needs CaDiCaL and
drat-trim, built from their public sources.

```sh
cd paper/checks
sh run_all.sh            # about two minutes on one core; writes out/*.log
```

| Script | What it checks | Paper |
|---|---|---|
| `rc6.c` | counts rainbow 6-cycles of a 6-coloured complete graph; makes random balanced colourings; searches by simulated annealing for balanced colourings with few rainbow 6-cycles; finds a nearby split by local search | Table 3 |
| `nearsplit.py d` | the sharpness colouring of Corollary 1.2 (minimum colour degree d-1, no rainbow 6-cycle) | Cor. 1.2 |
| `sc_orbits.py` | recounts Lemma 10.1: 175 orbits of split-compatible supports, with the stated numbers of common splits | Lemma 10.1 |
| `hand_example.py` | re-derives every step of the hand proof that the support $S_0$ is excluded (no SAT solver) | Prop. 2.1 |
| `bruteforce_test.py` | checks `rc6` against a brute-force enumeration of all 6-cycles | Sec. 12.4 |

The counter in `rc6.c` lists, for every ordered pair (x, y), the rainbow paths x-a-b-y by colour set, and pairs
paths with complementary colour sets and disjoint interiors. Each rainbow 6-cycle is found exactly 12 times.

## One certificate end to end

The matching-pattern certificate of Section 7.3 is `prover/lanes/LQD/certs/t3_c21_00_11.json`, and its independent
verifier is `prover/lanes/LQD/dqverify.py`. Build the solvers and point the verifier at them:

```sh
git clone --depth 1 https://github.com/arminbiere/cadical && (cd cadical && ./configure && make -j4)
git clone --depth 1 https://github.com/marijnheule/drat-trim && (cd drat-trim && make)
cp ../../prover/lanes/LQD/dqverify.py .
sed -i "s#^CADICAL = .*#CADICAL = '$PWD/cadical/build/cadical'#; s#^DRATTRIM = .*#DRATTRIM = '$PWD/drat-trim/drat-trim'#" dqverify.py
mkdir -p out/cert && python3 -I dqverify.py ../../prover/lanes/LQD/certs/t3_c21_00_11.json out/cert
```

Expected output (2 December 2026, CaDiCaL 3.1.0, drat-trim commit 2e3b2dc): `"header": "p cnf 8668 91977"`,
`"result": "s UNSATISFIABLE"`, `"check": "s VERIFIED"`, about 35 seconds in all.

## Results recorded on 2 December 2026

See `out/*.log`. Summary (rainbow 6-cycles; "nearest split" is an upper bound found by local search):

- sharpness construction, d = 2..6 (n = 13..37): 0 rainbow 6-cycles, colour degrees d-1 to d+1;
- random balanced colourings (20 n^2 swaps from a random Cayley colouring), n = 13, 25, 37, 49:
  1.7 to 2.2 percent of all 6-cycles are rainbow; nearest split far away;
- annealed toward few rainbow 6-cycles: n = 13 best 1105 (3 runs, nearest split <= 9 bad edges),
  n = 25 best 75851 (2 runs, <= 18 bad edges); n = 37, two short runs of 12000 steps that had not settled:
  1711821 and 1838175, nearest split <= 87 and <= 103 bad edges (from about 245).

## The formal proof

`lean/scripts/rebuild_from_clone.sh` rebuilds the Lean proof from a fresh clone (about 8 CPU-hours, 25 GB disk);
see `lean/REBUILD.md`.
