# Rebuild of `erdos811_C6_proved` from a fresh clone (lane L-REBUILD, 1 Dec 2026)

**Result: success.**  In a fresh clone of commit `63b463e7`, with nothing taken from the old
workspace except the hard-linked Mathlib packages (deviation 1), `lake build` (default target),
`lake build Erdos811.Remaining.Final Erdos811.General.C6` and the axiom check all succeed:
`Erdos811.erdos811_C6_proved` depends on `propext`, `Classical.choice`, `Quot.sound` and 1,835
`native_decide` axioms, no `sorryAx`, and its type is that of `Erdos811.erdos811_C6`.  Every one of
the 3,883 proof files that are not in git was regenerated; every regenerated file that has a checksum
or size of record is identical to it; 2,520 of the 2,524 `.olean`/`.ilean` files of the old build are
byte-identical in the fresh build and the other 4 differ only in the embedded path of the clone.
**No stage failed.**

One command, from a clone of the repository (branch `claude/eloquent-curie-163gzk`):

```bash
lean/scripts/rebuild_from_clone.sh all        # resumable; `… status` shows what is done
```

It needs: git, gcc/g++/make, python3 with numpy, scipy and python-sat, elan (the Lean toolchain of
`lean/lean-toolchain` is installed on first use), network access to GitHub (three SAT tools at pinned
commits; Mathlib and its dependencies if `lean/.lake/packages` is missing) and to `cache.mathlib.org`
(prebuilt Mathlib), at least 4 cores (several lane scripts pin their jobs to cores 2 and 3 with
`taskset`), 15 GB of RAM, and about 32 GB of free disk for a full checkout with a
freshly downloaded Mathlib (measured here: `.git` 1.0 GB, sparse checkout 2.5 GB (0.95 GB would do, §6),
Mathlib packages 7.9 GB, `lean/.lake/build` 13.1 GB at the end, generated proof files left on disk
1.4 GB, up to 3 GB of scratch files for a cube batch).  Time on 4 cores: 2 h 50 min of wall time,
8.3 h of CPU time.

## 1. What was run

1. **Clone** (network, not a local copy):
   `git clone --depth 1 --no-checkout --branch claude/eloquent-curie-163gzk https://github.com/samsonmaximus/erdos811-workspace /home/user/fresh811`
   (90 s, `.git` 1.0 GB), commit `63b463e7a59f58b6bce9c1f4f7a085d6aaa6ffc6`.  Sparse checkout
   (cone mode) of `lean`, `prover/lanes/{LQT,LQR,LQD,LQC,LAUD,LLEANG,LLEANQR,LLEANSTD,LLEANRD,LLEANCOV,LLEANMERGE,LLEANQA,LLEANP,REF_45}`,
   `pc_jobs/LQC_cover_pc` and the root files: 2.5 GB, 33 % of the tracked files (the full checkout is
   5.3 GB; the disk had 22 GB free and the build needs 13 GB).  §6 says which of these the build reads.
2. **Isolation.**  Every command of the rebuild ran through
   `lean/scripts/hide_dirs.sh /home/user/erdos811-workspace /home/user/lean811 /tmp/claude-0 -- …`:
   a private mount namespace (`unshare --mount`) in which the old workspace (with the only earlier
   build, `lean/.lake`), the old Lake project it was linked from, and the session scratch directory
   (with old solver binaries and scratch copies) are covered by empty read-only tmpfs mounts.  The
   symbolic links `/mnt/project-files/…` into the old workspace dangle inside it.  A read of any of
   these paths fails with "No such file or directory"; no log of the run contains such an error
   or any of the three paths (`grep` over all stage, batch and driver logs).
3. **`lean/scripts/rebuild_from_clone.sh`**: the stages `solvers`, `lean`, `tools`, `census` one by
   one (17:29–17:38 UTC), a test of the cube driver on two batches (B153, B111), then
   `CUBE_JOBS=3 lean/scripts/rebuild_from_clone.sh all` detached (`setsid nohup`), started 17:39:38 UTC,
   finished 20:20:21 UTC with the axiom check.  Afterwards (20:27–20:35) the script got its stage `extras` and a
   filter for Lake's warning flood (§8), and `final axioms extras` were run with the edited script
   (`final`: everything up to date, 34 s; `axioms`: same output).  No stage failed and nothing was restarted.

## 2. Final output

`lake env lean` on

```lean
import Erdos811.Remaining.Final
import Erdos811.General.C6
open Erdos811 in
example : type_of% @erdos811_C6 := erdos811_C6_proved
#check @Erdos811.erdos811_C6_proved
#print axioms Erdos811.erdos811_C6_proved
```

prints (full text, 117,559 bytes, sha256 `dcfc85c8…77052bd`, kept as
`prover/frontier/REBUILD/records/axioms.txt`):

```
Erdos811.erdos811_C6_proved : ∃ d₀,
  ∀ d ≥ d₀, ∀ (χ : Erdos811.Colouring (Fin (6 * d + 1))), Erdos811.Balanced d χ → Erdos811.HasRainbowC6 χ
'Erdos811.erdos811_C6_proved' depends on axioms: [propext, Classical.choice, Quot.sound, … 1,835 more …]
```

and the summary of the stage `axioms` (declaration names with digits replaced by `N`):

```
axioms: 1838 in all; standard: propext, Classical.choice, Quot.sound; native_decide: 1835; other: none
      1  Erdos811.Census.genClauses_unsat
      1  Erdos811.Census.maskImageOk_eq
      3  Erdos811.Cert.ClassA.check_qdN
     38  Erdos811.Cert.ClassA.check_sN
      1  Erdos811.Cert.ClassA.cubes_all
      1  Erdos811.Cert.ClassA.listed_all
      1  Erdos811.Cert.ClassA.namedQD_masks
      1  Erdos811.Cert.ClassA.recs_all
    170  Erdos811.Cert.ClassAQR.check_rN_N
     51  Erdos811.Cert.ClassAQR.cover_rN
      1  Erdos811.Cert.ClassAQR.namedQR_masks
    118  Erdos811.Cert.CoverSingles.check_cN_N
     16  Erdos811.Cert.CoverSingles.cover_cN
      1  Erdos811.Cert.CoverSingles.cover_cNL
      1  Erdos811.Cert.CoverSingles.cover_cNRL
      1  Erdos811.Cert.CoverSingles.cover_cNRRL
      1  Erdos811.Cert.CoverSingles.cover_cNRRR
      1  Erdos811.Cert.Cubes.certifiedCubes_covered
    216  Erdos811.Cert.Cubes.check_bN
     68  Erdos811.Cert.RowDichSingles.check_fN
    272  Erdos811.Cert.RowDichSingles.check_sN
      1  Erdos811.Cert.RowDichSingles.singlesFinite_split
      1  Erdos811.Cert.RowDichSingles.singlesSample_split
     70  Erdos811.Cert.Singles.check_cN
    282  Erdos811.Cert.Singles.check_hiN
      5  Erdos811.Cert.Singles.check_loN
      1  Erdos811.Cert.starN_check
      1  Erdos811.Cert.tN_check
      1  Erdos811.Pp.enumCheck_ok
    171  Erdos811.Pp.rec_N
      2  Erdos811.QA.Cert.fbN_ok
    333  Erdos811.QA.Cert.pN_ok
      1  Erdos811.QA.dataOk_eq
      1  Erdos811.QA.gen_eq
      1  Erdos811.QA.tablesOk_eq
RESULT: OK (standard axioms and native_decide only, no sorryAx)
```

The list of 1,838 names is identical, in the same order, to the one recorded when the theorem was
first built (`prover/lanes/LLEANQR/axioms_erdos811_C6_proved.txt`).  Build messages:
`lake build` (default) "Build completed successfully (19662 jobs)";
`lake build Erdos811.Remaining.Final Erdos811.General.C6` "Build completed successfully (20753 jobs)";
afterwards `lake build --no-build Erdos811 Erdos811.Remaining.Final Erdos811.General.C6`
"All targets up-to-date (20806 jobs)".  The only `sorry` in the build is the statement stub
`Erdos811.erdos811_C6` (`Erdos811/Statement.lean:177`), as before.

## 3. Tool versions

| tool | version | source |
|---|---|---|
| Lean | 4.37.0-rc1 (commit 0b77e12952ad), Lake 5.0.0-src+0b77e12 | `~/.elan` (elan 4.4.0), already on the machine |
| Mathlib | `v4.37.0-rc1`, commit 31ce06eaadf4 (and 8 dependencies, `lake-manifest.json`) | see deviation 1 |
| CaDiCaL | 3.1.0, commit e4d9bd93af444c6575a908a24da2c4130cb2a1c7 | built in the clone (`solvers/`) from GitHub |
| drat-trim | commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985 | built in the clone from GitHub |
| kissat | 4.0.4, commit 8af8e56f174b778aef3aa45af9f739b2a5f492c2 | built in the clone from GitHub |
| gcc | 13.3.0 (Ubuntu 24.04) | system |
| Python | 3.13.18, numpy 2.5.3, scipy 1.18.1, python-sat 1.9.dev25 | system site-packages (no venv) |
| machine | 4 cores Intel Xeon 2.1 GHz, 15 GB RAM, no swap, Linux 6.18 | |

The three solver commits are the ones of the old `solvers/` directory (which `setup_container.sh` had
cloned at whatever was current on 25 Nov); `rebuild_from_clone.sh` now pins them.  With these commits
every proof file that has a checksum of record came out byte-identical (§5).

## 4. Stages: time and memory

Wall time, CPU time (user + system of all child processes) and the largest resident set of a single
process, from `scripts/timemem.py` around each stage.  `cubes` ran in the background next to the
stages `m1` … `qr`; all `lake build` calls are serialized by one lock, so wall times of the stages that
build include waiting for it.

| stage | finished (UTC) | wall | CPU | peak RSS of one process |
|---|---|---|---|---|
| solvers | 17:30:52 | 53 s | 161 s | 0.3 GB |
| lean | 17:32:17 | 80 s | 17 s | 0.8 GB |
| tools | 17:37:04 | 282 s | 87 s | 4.0 GB |
| census | 17:38:09 | 48 s | 48 s | 1.5 GB |
| cubes | 20:19:06 | 9567 s (2.66 h) | 20586 s (5.72 h) | 4.8 GB |
| m1 | 17:40:29 | 50 s | 49 s | 0.3 GB |
| m2 | 17:41:29 | 60 s | 59 s | 0.8 GB |
| avg | 17:47:18 | 348 s | 406 s | 0.1 GB |
| rd | 17:50:43 | 204 s | 286 s | 0.6 GB |
| cov | 17:51:54 | 71 s | 132 s | 0.5 GB |
| default | 18:01:01 | 546 s | 1606 s (0.45 h) | 6.6 GB |
| std | 18:14:11 | 790 s (0.22 h) | 983 s (0.27 h) | 4.3 GB |
| qr | 19:10:32 | 3380 s (0.94 h) | 5332 s (1.48 h) | 4.1 GB |
| final | 20:20:17 | 70 s | 82 s | 4.5 GB |
| axioms | 20:20:21 | 4 s | 4 s | 4.4 GB |
| extras | 20:35:30 | 432 s | 756 s (0.21 h) | 7.7 GB |
| **sum of the stages** (without extras) | | 15560 s (4.32 h) | 29845 s (8.29 h) | |

Elapsed: 17:29:59 (first stage) to 20:20:21 UTC (axiom check) = 2 h 50 min; the two test batches before
`all` add about 70 s of CPU to the sum.  Least `MemAvailable` seen (sampled once a minute): 8.6 GB of
15 GB.  Largest processes: `lean` on Mathlib-importing modules, 4.0–4.9 GB resident in the batch
builds, up to 6.6 GB in the default target and 7.7 GB in `extras` (mostly mapped `.olean` files);
drat-trim on the largest `ab20` batch 3.5 GB; the lane exporter 2.4 GB.

Inside `cubes` (216 batches, `prover/frontier/REBUILD/records/cube_batches.jsonl`): export and LRAT
generation 3.9 h of CPU, `lake build` 1.8 h of CPU.  The per-batch `lake build` is serialized by the
lock (1.3 h of module time in all, 22 s per batch, plus about 15 s of Lake start-up per call) and is
what bounds the wall time once the 16 `ab20` batches (1.1 h with 2 jobs) are done.  The estimates
of `HANDOFF.md` (10–12 CPU-hours in all) and `lean/README.md` (the cubes about 8) were too high: 8.3
CPU-hours, of which the cubes 5.7.

## 5. Did it reproduce the files of record?

`python3 scripts/rebuild_compare.py` (after the run):

| what | files or batches | result |
|---|---|---|
| census: `phi_gen.cnf`, `phi_gen.r.lrat` | 2 | md5 identical to `lean/README.md` (`39591a6c…`, `6217c72b…`) |
| rd: `.lake/rd/*.lrat` | 678 | all md5 identical to `prover/lanes/LLEANRD/lrat_md5.json` (incl. the kissat proof of S5c) |
| cov: `.lake/cov/*.lrat` | 223 | all md5 identical to `prover/lanes/LLEANCOV/lrat_md5.json` |
| qr: pruned files and proofs in `.lake/qr` | 340 | all md5 identical to `prover/lanes/LLEANQR/qr_files_md5.json` (170 pruned JSON, 158 CaDiCaL and 12 kissat proofs) |
| cubes: exported certificates | 216 | md5 identical to `LQC/results_cert.jsonl` (checked by the driver before anything else) |
| cubes: clauses, DRAT, LRAT, lratz, certificate and `.olean` sizes | 216 | all identical to `prover/lanes/LLEANG/batches.jsonl` |
| std: clauses, variables, DRAT, LRAT, lratz and `.olean` sizes | 38 | all identical to `prover/lanes/LLEANSTD/batches.jsonl` |
| m1, m2, avg, std stars | 4 + 22 + 2,142 + 3 | no checksum of record existed; md5 now in `prover/frontier/REBUILD/records/proof_md5.txt` (3,413 files with rd, cov, qr, census) |

Other checks:

- **Generated Lean modules.**  The drivers ran with `E811_KEEP_MODULES=1`: the regenerated text of all
  432 cube modules and 76 std modules is identical to the files in git.  After the build the other
  generators were run again (`cube_driver.py all` and `list`, `std_driver.py all`, `std_stars.py`,
  `make_singles_aw0.py --lean`, `make_singles_thr.py --lean`, `rd_make.py --lean`, `cov_make.py --lean`,
  `qr_make.py --lean` from the rebuild's own records, `avg_base.py --write`): `git status` shows no
  change in `lean/Erdos811` or `lean/data`.  So the tracked generated modules are exactly what the
  tracked generators produce from the tracked data.
- **Build products against the old build** (read-only, after the run, outside the namespace;
  sha256 of all `.olean`/`.ilean` under `.lake/build/lib/lean`): the fresh build has 2,532 files, the
  old one 2,524; all 2,524 are in the fresh build, **2,520 byte-identical (9.76 GB)**, among them
  `Erdos811/Remaining/Final.olean` and all 216 + 216 cube modules.  The 4 others
  (`Census/AvgSingle`, `General/C5`, `General/C6`, `General/RainbowTriangle`, 8 or 16 bytes longer in
  the old build) each contain the absolute path of their source file once; with the path of the clone
  replaced, their strings are identical.  The 8 extra files are `LratCheck`, `PpMain`, `QADump`,
  `Pprime/Emit` (executables the old build had not kept).  List with hashes:
  `prover/frontier/REBUILD/records/olean_sha256.txt`.
- **P′ data in git (bonus).**  `lean/data/pp` (171 `.desc` and 171 `.lrat`, tracked) was regenerated
  with `scripts/pp/make_cert.sh` into a scratch directory: 171 of 171 pairs byte-identical to git
  (27 min with 2 jobs).  The class (a) data `lean/data/qa` was not regenerated (not attempted).
- **The hard-linked packages were not written to**: inode, size and mtime of all 150,937 files of the
  old `lean/.lake/packages` are the same before and after, and the fresh tree still consists of
  exactly these inodes.

## 6. What the build reads

Everything the Lean sources include is listed by `python3 scripts/list_includes.py --summary`:
7,665 files, of which 3,782 are in git (`lean/data` 733, `prover/lanes/LQT` 3,017, `LQR` 24, `LQD` 8)
and 3,883 are generated (`lean/.lake/`: avg 2,142, rd 678, cubes 432, qr 340, cov 223, std 41, m2 22,
m1 4, census 1).  The generators read in addition: `prover/lanes/LQT/sf_closed.json`,
`sf_closed_new.json`; `prover/lanes/LLEANRD/pairs.json`, `LLEANCOV/covers.json`, `LLEANQR/covers.json`;
170 files `prover/lanes/LQR/certs/*.json.gz`; lane L-QC's engine `prover/lanes/LQC/cq.py`, `cq2.py`,
`cq3.py`, the 199 files `LQC/cubes_<tag>.jsonl`, 66 pools `LQC/state_<tag>/pool.pkl` and 133 packed
pools `pc_jobs/LQC_cover_pc/results/packed/<tag>/pool.pkl.gz`.

**Smallest sparse checkout (cone mode) that contains all of this:**

```
lean
prover/lanes/LQT/certs      prover/lanes/LQT/certs_sf      (LQT's top-level files come with them)
prover/lanes/LQD/certs      prover/lanes/LQR/certs         prover/lanes/LQC
prover/lanes/LLEANRD        prover/lanes/LLEANCOV          prover/lanes/LLEANQR
pc_jobs/LQC_cover_pc/results/packed
prover/lanes/LLEANG         prover/lanes/LLEANSTD          (only for scripts/rebuild_compare.py)
```

2.5 GB; 0.95 GB without the 234 files `prover/lanes/LQT/certs/pc_*` that nothing includes (the
decompressed PC certificates; 8 other `pc_*` files are included and needed).  Not needed although
checked out for the run: `prover/lanes/{LAUD,LLEANMERGE,LLEANQA,LLEANP,REF_45}`, `LQC/p2certs`, the
root files.  How this was established: the run itself used the larger checkout of §1; the list above
was derived from the scripts and checked in a second checkout with exactly these directories, in
which every tracked include file is present, the generators' input phases run and reproduce the
tracked modules, and every pool, cube list and certificate named by the batch lists exists.  A full
rebuild in that minimal checkout was **not** run.  (An access-time survey of the files read was also
made, `records/readset_depth3.txt`; it agrees at directory level but undercounts files, because git's
own scan after the checkout had already bumped the access times of part of them.)

## 7. Deviations

1. **Mathlib was not downloaded again.**  `lean/.lake/packages` (7.9 GB, 150,937 files) is a hard-link
   copy (`cp -al`, made before entering the namespace) of the old workspace's `lean/.lake/packages`:
   the nine packages are at the commits of `lake-manifest.json` with clean git trees (checked by the
   stage `lean`), their build products are the official prebuilt cache (`lake exe cache get`,
   25 Nov, per `lean/README.md`), and `lake build --no-build Mathlib` reports "All targets up-to-date
   (18289 jobs)".  Reason: disk (22 GB free; a fresh unpack is 7 GB more than the hard links).  The
   branch of `rebuild_from_clone.sh` that runs `lake exe cache get` when `.lake/packages/mathlib` is
   missing was therefore **not exercised**.  The build
   products of Mathlib themselves were not compared with a fresh download.
2. **Sparse checkout** instead of a full one (disk), narrowed once more during the run: the 234 files
   `prover/lanes/LQT/certs/pc_*` that no Lean source includes (1.56 GB) were removed from the working
   tree (`git update-index --skip-worktree`) at 18:20 UTC to gain disk; none had been read.
3. **Toolchain, compiler and Python packages** are the machine's (`~/.elan`, system gcc, system
   site-packages); no solver binary of the machine was used (there is none on `PATH`; the scripts use
   `solvers/…`, built in the clone).
4. **Proof files deleted during the run** to gain disk, after their modules were built and their md5
   were written to `lean/.lake/rebuild/proof_md5_part1.txt`: `.lake/avg`, `.lake/rd`, `.lake/cov`,
   `.lake/std/stars` (574 MB) at 18:16 UTC.  (The cube and std drivers delete each batch's proof after
   its build anyway.)  Lake does not track `include_str` files; the final `lake build` of the default
   target reported everything up to date.
5. `CUBE_JOBS=3` for the batches after the 16 `ab20` ones (the script's default is 2).

## 8. Tracked files changed, and why

In `lean/scripts/` unless said otherwise.  The run of record used these versions, except for the two
changes marked "after the run".

| file | change | why |
|---|---|---|
| `cube_driver.py` | `E811_LOGDIR`: records to `DIR/cube_batches.jsonl` instead of the tracked `LLEANG/batches.jsonl` | the tracked log says all 216 batches are done, so a fresh clone would have rebuilt nothing |
| | packed pools: if `LQC/state_<tag>/pool.pkl` is missing, unpack `pc_jobs/…/packed/<tag>/pool.pkl.gz` into the scratch directory | **the pools of the 133 PC runs are untracked and no script unpacked them**: without this 133 of 199 tags fail |
| | the proof encoding (`.lrat` or `.lratz`) is taken per batch from the module in git | 12 modules of record (B000–B007, B031, B044, B080, B111) include plain `.lrat`; the driver as committed would have rewritten them to `.lratz` |
| | `E811_KEEP_MODULES=1`: existing modules are compared, never overwritten; scratch files of a failed batch are removed; stop threshold `E811_MIN_FREE_GB` (default 2 GB, was a fixed 4 GB) | a rebuild must check the modules of record, not replace them; disk |
| `std_driver.py` | `E811_LOGDIR`, `E811_KEEP_MODULES` as above | same reason (tracked `LLEANSTD/batches.jsonl`) |
| `rd_make.py`, `cov_make.py`, `qr_make.py`, `rd_build.py`, `qr_build.py` | `E811_LOGDIR`: `lrat.jsonl` / `builds.jsonl` records go there | keep the lanes' tracked records unchanged by a rebuild |
| `make_cube_cert.sh` | packed pool fallback as in the driver | `make_m2_lrat.sh` needs the PC run `epD_3` |
| `pp/make_cert.sh`, `pp/run_all.sh` | `/home/user/erdos811-workspace` and the session scratch path replaced by paths relative to the script; `PPOUT` | the only hard-coded absolute paths in `lean/scripts` (they regenerate the tracked `data/pp`; not needed for the build; tested, §5) |
| `rebuild_from_clone.sh` (new) | the one script | after the run: stage `extras`, the warning filter in `lakebuild`, comments with the measured values; `final`, `axioms`, `extras` were run with the edited script |
| | after the run, by the lead: the stage `solvers` cleans a solver checkout whose commit it had to change (`git clean -fdx`) | a `solvers/` made by `setup_container.sh` (unpinned) would otherwise keep its binaries of another version; tested on drat-trim only (the rebuilt binary has the md5 of the run of record), not in a full run |
| `hide_dirs.sh` (new) | mount-namespace wrapper | the isolation of §1 |
| `list_includes.py` (new) | lists the include files, per directory or per import closure; `--check` | pre-flight checks of the stages; §6 |
| `rebuild_compare.py` (new) | comparison with the lanes' records, md5 manifest | §5 |
| `lean/README.md` | pointer to the script and to this file | |
| `lean/REBUILD.md` (new) | this file | |

No Lean source, no data file and no lane record was changed.  `git status` in the clone after the run
shows only the files above.

## 9. What did not reproduce, and what was not done

Nothing failed to reproduce.  What was not done or not tested:

1. `lake exe cache get` from an empty `.lake/packages` (deviation 1): the script has the branch, it
   was not run.  `lean/README.md` ("Set-up from nothing") describes the same steps, also only probed.
2. A full rebuild in the minimal checkout of §6, and a rebuild with a full (non-sparse) checkout.
3. `Erdos811/Cert/ClassAQR/Axioms.lean` (a `#print axioms` file outside every target) is the one
   module of `lean/Erdos811` that was not built; the build of record had deleted its outputs too
   (Lake stores 0.5 GB of warnings in its trace).  All other 1,260 modules have an `.olean`.
4. The class (a) completeness data `lean/data/qa` (tracked) was not regenerated; `lean/data/pp` was.
5. The solvers were pinned to the commits of the build of record.  Whether newer solver versions give
   proofs that Lean accepts was not tried (they should: Lean checks whatever proof it is given; but
   sizes, times and the pruned QR files could change).
6. `setup_container.sh` still clones the solvers at whatever is current; it was not changed or used.  (The stage
   `solvers` now replaces such a checkout by the pinned one, §8.)
7. The rebuild ran on the machine that made the first build: the toolchain in `~/.elan`, gcc and the Python
   packages were already there.  A run in a different container has not been made.

Things a new container should know:

- **Disk.**  Lake's "designed for use with the module system" warnings made the log of the default
  build 0.8 GB and that of `final` 3.6 GB; with the trace files Lake keeps (`General/C6.trace` 0.5 GB,
  `Remaining/Final.trace` 0.25 GB) the free disk went down to 2.2 GB at the end of the run.
  `rebuild_from_clone.sh` now drops these lines from its logs.
- The batch drivers delete each proof after its module is built, and Lake does not track include
  files: if a module that the modules of the 254 batches import changes, the cube and std stages must be run
  again (remove `lean/.lake/rebuild/cubes.done`, `std.done` and the two jsonl files).
- Records of this run: `prover/frontier/REBUILD/` (`NOTES.md`, the running log; `records/`).
