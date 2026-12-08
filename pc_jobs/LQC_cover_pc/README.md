# PC job LQC_cover_pc: finish the bulk cover of class (b) of Q′ (28 Nov 2026)

## What this job does
- Q′ is attacked support pattern by support pattern. Class (b) has 532,556 pattern classes. A "universal" engine excludes whole groups of classes at once: each exclusion is a *cube*, with a machine-checked certificate.
- About 5,000 classes of class (b) have not been processed yet. The cloud container did this with 2 workers at about 200 classes per 20 minutes. This job runs the same program with one worker per core.
- Each worker runs *epochs*. One epoch = `cover.py` (finds cubes; 400 CPU-seconds) followed by `certify.py` (re-derives every clause from integer multipliers with an independent verifier, CaDiCaL proof, drat-trim check).
- Workers share one directory and skip classes that another run has already covered, so they do not repeat each other.
- **Nothing here decides the problem.** The outcome is: more classes excluded with certificates, plus a list of classes the depth-1 engine cannot exclude (status FEASIBLE), which go to the next method.

## Setup
1. Get the branch `claude/eloquent-curie-163gzk` of the repository (fetch and check it out, or merge it into your working branch). Work in `prover/lanes/LQC/`.
2. Python 3 with `numpy`, `scipy` (1.9 or later), `python-sat`:
```bash
python3 -m pip install numpy scipy python-sat
```
3. Rebuild the small C library (the one in the repository was built on the cloud machine):
```bash
gcc -O2 -shared -fPIC -o covlib.so covlib.c
```
4. Set three environment variables: a scratch directory, and the paths of the CaDiCaL and drat-trim binaries used for the (H)_24 job.
```bash
export LQC_SC=/root/lqcscratch CADICAL=/path/to/cadical DRATTRIM=/path/to/drat-trim
```
5. Check the starting state. It should print about 532,556 classes and about 5,000 "not yet processed".
```bash
python3 pc_count.py
```

## Smoke test (about 5 minutes)
Run one short epoch on a slot letter that is not used later, and check that it is certified:
```bash
./epochs_pc.sh Z 1 1 120
```
```bash
tail -2 $LQC_SC/epZ_1.log
```
```bash
grep '"tag": "epZ_1"' results_cert.jsonl | grep -c '"certified": true'
```
The log must end with a line `done epZ_1 supports processed … cubes …`, and the count must be at least 1 if the epoch found cubes. If `certify_epZ_1.log` in the scratch directory shows an error, stop and report it; do not start the workers.

## Run
One worker per core, slot letters C, D, E, … (A and B were used in the cloud; never reuse a letter). For 12 workers:
```bash
for s in C D E F G H I J K L M N; do (setsid nohup ./epochs_pc.sh $s 1 200 400 > $LQC_SC/slot_$s.out 2>&1 &); done
```
- Memory: about 1 GB per worker.
- A worker stops by itself when an epoch finds nothing left to process, and writes a line to `$LQC_SC/epochs_pc_<slot>.log`.
- Progress at any time: `python3 pc_count.py`. "not yet processed" must go down to 0.
- Expected duration: unknown; the remaining classes are the hard tail. Rough guess 3 to 8 hours with 12 workers. If "not yet processed" has not moved for an hour, report it.
- A worker that is killed can be restarted with the same command: finished epochs are skipped, and an interrupted epoch resumes from its last checkpoint.

## What to push (branch `pc-results`, same hourly routine as before)
New files only, at their paths under `prover/lanes/LQC/`:
- `cubes_ep<slot>_<k>.jsonl`, `results_cover_ep<slot>_<k>.jsonl` (small).

The run states are needed to regenerate the certificates, but raw they are 3 MB per epoch. Push them packed (about 0.1 to 1 MB per epoch), not raw:
```bash
python3 pc_pack.py ../../../pc_jobs/LQC_cover_pc/results/packed
```
This writes `packed/<tag>/pool.pkl.gz` and `packed/<tag>/status.npz` for every PC run and is safe to repeat before each push. Do not push `state_ep*/` directories themselves.

And under `pc_jobs/LQC_cover_pc/results/`:
- `results_cert_pc.jsonl`: the lines of `prover/lanes/LQC/results_cert.jsonl` whose tag starts with `epC` … `epN` or `epZ` (do NOT push the shared `results_cert.jsonl` itself; the cloud appends to it too),
```bash
grep -E '"tag": "ep[C-NZ]_' results_cert.jsonl > ../../../pc_jobs/LQC_cover_pc/results/results_cert_pc.jsonl
```
- the output of `python3 pc_count.py`, the `epochs_pc_*.log` files, and a short STATUS.txt (workers running, epochs done, any batch with `"certified": false`).

Do not push scratch files (certificates, CNFs, proofs); `certify.py` deletes them after checking.

## What to report at the end
- The final `pc_count.py` output.
- The number of certified batches and whether any batch has `"certified": false` (there should be none; if there is one, give its record).
- The number of classes with status FEASIBLE or undecided found by the PC runs (they are expected; they are the input of the next method).

## Not part of this job
- The 19 known classes that resist every method so far; they need a new argument, not more of this run.
- The depth-2 designs on the new FEASIBLE classes; the cloud runs them after merging these results.
