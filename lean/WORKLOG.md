# Development log of the formalization (28 Nov to 1 Dec 2026)

This is the working log of the Lean formalization, kept as a record. It was written while the proof was
being built, so its status lines describe intermediate states, and its absolute paths and section numbers
refer to the working repository and to earlier drafts of the paper. For the current state see
[`README.md`](README.md).

Lake project `Erdos811`. Toolchain `leanprover/lean4:v4.37.0-rc1` (file `lean-toolchain`), Mathlib at tag
`v4.37.0-rc1` (commit `31ce06ea`, pinned in `lake-manifest.json`).

Status of the files (29 Nov 2026, after lane L-LEAN-G: merge of `lean_q/` as `Erdos811/Census/`,
symmetries, the assembly of `Q′_det(𝒢*)`): everything in the default target compiles with `lake build`,
provided the generated proof files exist (see "Building the certificate theorems" below). One `sorry`: the
target theorem `Erdos811.erdos811_C6` in `Erdos811/Statement.lean`. `native_decide` in the default target:
370 — the ten of rounds 1–3 (`c2867_AW_s00c0_unsat`, `t3_check`, `star12_check`, `full36_check`,
`c5103C2_check`, `c3043_check`, `c10125_check`, `c43443_check`, `cubeEpD3_check`, `cubeRg3_check`), the two
of the census (`Census.genClauses_unsat`, `Census.maskImageOk_eq`), 70 of the average-word classes
(`Cert.Singles.check_c<cls>`), one data check (`Cert.Singles.aw0Masks_sample`) and 287 of the scheme
`S(θ)` (`Cert.Singles.check_hi<cls>`, `check_lo<cls>`, one per certificate); plus, outside the default
target, one per cube batch (`Cert.Cubes.check_b<idx>`) and the coverage check of `Cert/Cubes/All.lean`. `Erdos811/Axioms.lean` prints the axioms of every main theorem during the build.
`QDET_PLAN.md` lists the statements that remain for `Q′_det(𝒢*)`.

The chain to the target, as far as it is in Lean (all with the axioms `propext`, `Classical.choice`,
`Quot.sound` only):

  `Pprime` and `Qdet 𝒢` (statements, `ThmA/Inputs.lean`; not proved)
  ⟹ `Core` (`core_of_Pprime_Qdet`, `ThmA/Main.lean`: TOP_v2 Part A, Theorem A)
  ⟹ the statement of `erdos811_C6` (`erdos811_C6_of_Core`, `Lim/Main.lean`: Theorem LIM, rounding, Theorem L5);
  together: `erdos811_C6_of_Pprime_Qdet`.

and, from the case analysis (`Census/Assembly.lean`, lane L-LEAN-G):

  `ClassBCubesExcluded`, `ClassBSinglesExcluded 𝒢*`, `ClassAExcluded 𝒢*` (statements, `Census/Excluded.lean`)
  ⟹ `Qdet 𝒢*`, `𝒢* = Gstar avgBase` (`qdet_of_parts`: Birkhoff, Lemma 4.5, `classB_complete`)
  ⟹ with `Pprime`, the statement of `erdos811_C6` (`erdos811_C6_of_parts`).

**Merge of `lean_p/` and `lean_qa/` (lane L-LEAN-MERGE, 29 Nov 2026).** `Pprime` is proved
(`Erdos811.pprime`, `Erdos811/Pprime/`, from `lean_p/`), and so is `ClassBSinglesExcluded 𝒢*`
(`Cert.CoverSingles.classBSinglesExcluded`, lanes L-LEAN-RD, L-LEAN-COV); the consolidated top theorem is

```lean
theorem Erdos811.erdos811_C6_of_remaining (hcub : Census.ClassBCubesExcluded)
    (hA : Census.ClassAExcluded (Gstar Census.avgBase)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ
```

(`Erdos811/Remaining/Main.lean`, with an `example` that its conclusion is the type of `erdos811_C6`;
axioms printed by `Erdos811/Remaining/Axioms.lean`: the standard three and 1,013 `native_decide`
certificate checks, 172 of them P′'s). The completeness of the class (a) case analysis,
`QA.classA_complete` (`Erdos811/QA/Complete.lean`, from `lean_qa/`), is in the default target too.
Outside it, `Erdos811/Remaining/ClassA.lean` combines it with lane L-LEAN-STD's
`Cert.ClassA.classAExcluded_of_QR`: `erdos811_C6_of_cubes_QR (hcub) (hQR : ∀ S ∈ QA.namedQR,
Excluded (suppTables S))`. The P′ files are those of `lean_p/` unchanged; of `lean_qa/`, `QA/ClassA.lean`
and the copies of `Census/*`, `Lrat`, `Masks` and `data/census/` were dropped (identical to `lean/`'s, checked
by `lean_qa/scripts/check_copies.sh`), `QA/Defs.lean` imports `Census.Excluded` (lane L-LEAN-STD's copy,
`scripts/std_check_qa_copies.sh`), and the proof paths of `QA/Cert/*.lean`, `QA/Tests.lean` are
`data/qa/lrat/`, `data/qa/test/`.

The computable part of the engine (`Lrat`, `Masks`, `Engine/Defs`, `Engine/Cert`, `Engine/Cube`) is the
library `Erdos811Engine` of `lakefile.toml`, built with `precompileModules = true`: `native_decide` then runs
the checker as native code (5 to 15 times faster than in the interpreter).

| File | Content |
|---|---|
| `Erdos811/Statement.lean` | the target statement, definitions, sanity lemmas, the cyclic colouring of K_13 |
| `Erdos811/Words.lean` | **round 2**: words, balanced, table, agreement, sc, rainbow-free, d-covering, pair of record (paper Section 3), basic facts; **round 3**: `avgG`, `avgGBar`, `AvgTriple`, `Averaging` (TOP_v2 §1.3) |
| `Erdos811/Masks.lean` | the 20 masks, the average-word functional `gAW`, computable (no Mathlib) |
| `Erdos811/Engine/Defs.lean` | **round 2**: instances, cuts, the clause set, the checker `Engine.check` (no Mathlib); **round 3**: support given by `S` and `pos`, cut clauses with the support free, extension clauses, `checkBatch` for batches of cubes |
| `Erdos811/Engine/Cert.lean` | reader of the lanes' certificate files, images of cuts, `checkCert`, `checkCertH`, `checkCertZ`, **round 3**: `checkCertAvg` (untrusted code, no Mathlib) |
| `Erdos811/Engine/Cube.lean` | **round 3**: reader of lane L-QC's certificates for universal instances (designs L1, RG, RGL, S, SP), `checkCubes` (untrusted code, no Mathlib) |
| `Erdos811/Engine/Mass.lean` | masses of types; marginals (F1), balance (F2) in weighted form |
| `Erdos811/Engine/Sound.lean` | truth assignment of a configuration; soundness of clause families (1)-(4); guards |
| `Erdos811/Engine/CutSound.lean` | the cut rule for the checker's multipliers; soundness of the cut clauses (5) |
| `Erdos811/Engine/Main.lean` | configuration lemma (paper Lemma 5.1, with a free choice), DIMACS link, soundness of the checker (paper Theorem 5.3) and of `checkBatch` (paper Theorem 5.10) |
| `Erdos811/Engine/Final.lean` | from "the checker accepts this file" to statements about families of words |
| `Erdos811/Engine/Avg.lean` | **round 3**: averaging certificates (paper Theorem 6.2 / TOP_v2 Proposition A.8, the step that uses the six instances) |
| `Erdos811/Cert/AvgC3043.lean`, `AvgC10125.lean` | **round 3**: two average-word classes of lane L-QT end to end (`no_record_c3043`, `no_record_c10125`) |
| `Erdos811/Cert/AvgC43443.lean` | **round 3**: six instances with a general averaging functional (`no_record_c43443_low`, region `t ≤ 1.02 λ`) |
| `Erdos811/Cert/CubeEpD3Check.lean`, `CubeEpD3.lean` | **round 3**: the batch `epD_3 cubes 0..24` of lane L-QC (design L1), `no_record_cubeEpD3` (generated by `scripts/mk_cube_lean.py`) |
| `Erdos811/Cert/CubeRg3Check.lean`, `CubeRg3.lean` | **round 3**: the batch `rg3 cubes 0..1` (design RG, join nodes), `no_record_cubeRg3` |
| `Erdos811/Cert/Matching.lean` | **milestone M1**: `no_record_matching` (certificate `LQD/certs/t3_c21_00_11.json`) |
| `Erdos811/Cert/Star.lean` | `no_record_star12` (star with conditional words and hypotheses) |
| `Erdos811/Cert/Full.lean` | `no_record_full` (all 36 cells) |
| `Erdos811/Cert/RowDich.lean` | `c5103_C2` (a row-dichotomy instance with a zero row) |
| `Erdos811/L5/` (`Basic`, `Sidorenko`, `Walks`, `Split`, `Main`) | **merged from `lean_l5/`**: Theorem L5 (`L5`, `L5_real`, `badGraph`) |
| `Erdos811/Top/` (`Defs`, `Rounding`, `Main`, `Sanity`, `DegenerateWalks`) | **merged from `lean_l5/`**: `ColourGraphon`, (B1)–(B3), `cost`, `IsSplit`, `Core`, `LIM`; rounding; `erdos811_C6_of_Core_LIM`; sanity lemmas; Lemma B.1 |
| `Erdos811/Lim/` (9 files) | **merged from `lean_l5/`**: Theorem LIM (`lim : LIM`), `erdos811_C6_of_Core` |
| `Erdos811/ThmA/Inputs.lean` | **Theorem A**: the two finite inputs `Pprime`, `Qdet 𝒢` (and `PQ 𝒢`) as propositions over the definitions of `Words.lean`; sanity lemmas; `qdet_of_no_record` |
| `Erdos811/ThmA/Trials.lean` | marginals of finite product measures, the "independent trials" bound, a limit |
| `Erdos811/ThmA/Normalize.lean` | TOP_v2 A.0: normalisation `Σ_c W_c = 1` everywhere |
| `Erdos811/ThmA/Colour.lean` | TOP_v2 A.1: the colour function `col`, `Leb{z : col = a} = W_a` |
| `Erdos811/ThmA/Sample.lean` | TOP_v2 A.1–A.2: row space, words, sample family; the box formula (replaces Lemmas A.1, A.2, (T1)–(T3), B′.1) |
| `Erdos811/ThmA/RainbowFree.lean` | TOP_v2 A.3, A.4: balance and rainbow-freeness of the sample for a.e. columns |
| `Erdos811/ThmA/Covering.lean` | TOP_v2 A.5, A.6: Lemma B′; `ℙ{sample not d-covering} ≤ covBound d m → 0` |
| `Erdos811/ThmA/Averaging.lean` | TOP_v2 A.7: Lemma D′; `ℙ{sample not 𝒢-averaging} ≤ avgBound 𝒢 m → 0` |
| `Erdos811/ThmA/Closing.lean` | TOP_v2 A.9: Lemma A.9 and the closing step (Theorem F′ in a weak-law form) |
| `Erdos811/ThmA/Main.lean` | TOP_v2 A.10: `core_of_PQ`, `core_of_Pprime_Qdet`, `erdos811_C6_of_Pprime_Qdet`; non-vacuity of the hypotheses of `Qdet` |
| `CORE_PLAN.md` | plan and record of the formalization of Theorem A: design decisions, chain of statements, departures from TOP_v2 |
| `Erdos811/CutRule.lean` | round 1: the cut rule in abstract form (not used by the engine; kept as the readable statement) |
| `Erdos811/Kernel.lean` | round 1: two kernel lemmas (superseded by the W-sample lemmas of TOP_v2; nothing depends on them) |
| `Erdos811/Lrat.lean` | `DimacsUnsat`, the bridge from Lean core's verified LRAT checker, a DIMACS reader |
| `Erdos811/Cert/C2867AWs00c0*.lean` | round 1: one CNF refuted with `native_decide` and with the kernel |
| `Erdos811/Axioms.lean` | `#print axioms` for all main theorems |
| `Erdos811/Sym.lean` | **L-LEAN-G**: Lemma 4.5 (symmetries: tables, sc, record, balance, rainbow-free, covering under `π`), `Covering.mono`, Lemma 6.1 (`avgG_rename`, `avgGBar_rename`, `averaging_image`, `averaging_perm`), `RenameStable`, `Gstar` with `Gstar_finite`, `Gstar_pos`, `Gstar_stable` (from REF_50's scratch files) |
| `Erdos811/Census/Basic.lean`, `Data.lean`, `Gen.lean`, `GenUnsat.lean`, `Sound.lean`, `ClassBInv.lean`, `Complete.lean` | **merged from `lean_q/`** (namespace `ErdosQ` → `Erdos811.Census`; the copies of `maskSets`, `inB`, `inMask` and `Lrat` deleted in favour of `Erdos811/Masks.lean`, `Erdos811/Lrat.lean`): `classB_complete`; data in `data/census/` |
| `Erdos811/Census/Bridge.lean` | supports `supp`, `tsupp`, the action `actPair` of `Γ` on pairs and `supp_actPair`, `totalSupport_supp` (Birkhoff), `not_isSC_iff`, `cubeAgrees`, `matches_iff` |
| `Erdos811/Census/Batch.lean` | `CubeBatchExcludes d cubes` (the statement of a batch theorem, Theorem 5.10) |
| `Erdos811/Census/Excluded.lean` | Definition 4.6 (`Admissible`, `Excluded`, `ExcludedFor`), `cubeTables`, `suppTables`, the three propositions `ClassBCubesExcluded`, `ClassBSinglesExcluded`, `ClassAExcluded`; transport along `Γ`, covers, `cubeExcluded_of_batch` |
| `Erdos811/Census/AvgBase.lean`, `AvgBaseG.lean` | the 9 base triples of `𝒢*` (generated by `scripts/avg_base.py --write` from the averaging files of record), `avgBase_pos` |
| `Erdos811/Census/Assembly.lean` | `no_record_of_parts`, `qdet_of_parts`, `erdos811_C6_of_parts` (Theorem 6.2 with the cover of Proposition 7.1) |
| `Erdos811/Census/AvgCheck.lean`, `AvgSingle.lean` | single supports by averaging certificates: `checkAvgClass`, `checkAvgRegion` (no Mathlib) and `excludedFor_of_checkAvgClass`, `excludedFor_of_checkAvgRegion`, `ExcludedFor.of_thr_split` (order hypotheses removed by the stabiliser, thresholds of the scheme `S(θ)`) |
| `Erdos811/Cert/AvgC10125Full.lean` | `no_record_c10125_full` (REF_50) |
| `Erdos811/Cert/Singles/AW0Check.lean`, `AW0.lean` | the 70 classes closed by the average word alone (generated by `scripts/make_singles_aw0.py`): `aw0_excluded`, `aw0_mem_singlesSample` |
| `Erdos811/Cert/Singles/ThrCheck*.lean`, `Thr.lean` | scheme `S(θ)`: high regions of 282 classes (`hi_excluded`), both regions of 5 (`avg_excluded`) (generated by `scripts/make_singles_thr.py`) |
| `Erdos811/LratZ.lean` | compact encoding of LRAT text for the cube batches: `decodeLratZ`, `checkCubesZ` (no Mathlib; library `Erdos811Zip`, precompiled) |
| `Erdos811/Cert/Cubes/B<idx>Check.lean`, `B<idx>.lean`, `All.lean` | the certified class (b) cube batches (generated by `scripts/cube_driver.py`; not in the default target) |
| `Erdos811/Pprime/` (`Basic`, `Clauses`, `Reps`, `Enum`, `EnumCheck`, `EnumLemma`, `LemmaK`, `Symm`, `Reduction`, `Sound`, `Main`, `Axioms`, `Emit`, `Cert/R000`–`R170`) | **merged from `lean_p/`** (lane L-LEAN-P; plan and record `lean_p/PPRIME_PLAN.md`): `Erdos811.pprime : Pprime` (Theorem 4.2), Lemma 8.1 (`enum_classify`, `enumCheck_ok`), Lemma K, the P′ checker and its soundness (`noConfig_of_checkCube`, Proposition 8.3), 171 checker runs on the UNSAT cores in `data/pp/`; `Clauses`, `Reps`, `Enum` are the precompiled library `Erdos811Pp` |
| `PpMain.lean`, `scripts/pp/` | executable `ppcube` (emits the cube CNFs, untrusted) and the certificate pipeline of `lean_p/` (`make_cert.sh`, `run_all.sh`, `lrat_core.py`, generators `mk_reps.py`, `mk_cert_lean.py`, `mk_main.py`), paths adjusted to `lean/` |
| `Erdos811/QA/` (`Inflate`, `Core`, `Tree`, `FData`, `Pieces`, `RecData`, `Defs`, `IncludeBytes`, `Bridge`, `Counts`, `Sound`, `Assembly`, `Complete`, `Certs`, `Axioms`, `Tests`, `Cert/F0`, `F1`, `P000`–`P332`) | **merged from `lean_qa/`** (lane L-LEAN-QA; plan and record `lean_qa/QA_PLAN.md`): `QA.classA_complete` (the class (a) census is complete up to `Γ`), 335 LRAT checks against clause lists that Lean generates; the first seven files were copied earlier by lane L-LEAN-STD. The certificate modules, `Bridge`, `Counts`, `Tests` are the library `Erdos811QaCert`, which loads the native shared libraries of `Inflate`, `Core`, `Tree`, `FData`, `Pieces` (`dynlibs`) |
| `QADump.lean`, `scripts/qa/` | executable `qadump` (the 335 formulas as DIMACS, for the solver; untrusted) and the pipeline of `lean_qa/` (`run_all.sh`, `make_lrat.sh`, `lrat_pack.py`, `deflate.py`, `lat1.py`, `mk_certs.py`, `mk_data.py`, `build_certs.sh`, `cross_lqa.py`), paths adjusted to `lean/` |
| `Erdos811/Remaining/Main.lean`, `Axioms.lean`, `ClassA.lean` | **L-LEAN-MERGE**: `erdos811_C6_of_remaining`; axiom prints; `erdos811_C6_of_cubes_QR` (not in the default target) |
| `EngineMain.lean` | executable `engine emit CERT.json OUT.cnf`, `engine check CERT.json PROOF.lrat DEPTH`, and `engine emitcube` / `engine checkcube` for lane L-QC's certificates |
| `LratCheck.lean` | executable `lratcheck FILE.cnf FILE.lrat` |
| `scripts/make_lrat.sh`, `make_all_lrat.sh` | regenerate LRAT proofs for Lean's clause sets into `lean/.lake/m1/` |
| `scripts/make_m2_lrat.sh` | **round 3**: regenerates everything the round-3 theorems include, into `lean/.lake/m2/` |
| `scripts/make_cube_cert.sh`, `lqc_export.py` | export a batch certificate of lane L-QC from its stored pool (in a scratch copy of the lane's engine); prints the md5 to compare with `LQC/results_cert.jsonl` |
| `scripts/make_cube_lrat.sh`, `mk_cube_lean.py` | LRAT proof for a batch of cubes; generator of the two Lean files of a batch |
| `scripts/measure.py`, `timemem.py` | timing of the whole pipeline on one certificate; wall time and peak memory of a command |
| `scripts/lrat_renumber.py`, `lrat_trivial.py` | renumber a `drat-trim -L` proof; one-line proof when unit propagation refutes |
| `scripts/mk_lrat_lean.py`, `mk_lrat_kernel.py` | round 1 generators |
| `BLUEPRINT.md` | the formalization plan (addenda for rounds 2 and 3 at the end) |

## Building the certificate theorems (rounds 2 and 3)

**From a fresh clone, one command** (lane L-REBUILD, 1 Dec 2026): `lean/scripts/rebuild_from_clone.sh all`
builds the SAT tools at pinned commits, regenerates every proof file that is not in git (all the stages
below, and the cube, std and qr stages), builds the default target, `Erdos811.Remaining.Final` and
`Erdos811.General.C6`, and checks the axioms of `erdos811_C6_proved`.  It is resumable; `… status` shows
what is done.  The record of the first such rebuild (times, memory, checksums, what did and did not
reproduce byte for byte) is `REBUILD.md`.  The commands below are the individual stages, for reference.

The LRAT proofs are not in the repository (`*.lrat` is git-ignored; the largest is 66 MB), and neither are
the certificates of lane L-QC (the lane regenerates them from stored pools of cuts; so do we). They are made
for the clause sets that Lean itself emits:

```bash
cd /home/user/erdos811-workspace/lean
export PATH=$HOME/.elan/bin:$PATH
nice -n 10 taskset -c 2,3 lake build engine   # the executable that prints Lean's clause sets
./scripts/make_all_lrat.sh              # round 2: four LRAT proofs into .lake/m1/, about 1 minute
./scripts/make_m2_lrat.sh               # round 3: 18 LRAT proofs, 2 cube certificates and their proofs, into .lake/m2/
nice -n 10 lake build Erdos811.Census.Gen && ./scripts/make_census_lrat.sh   # REQUIRED: .lake/census/phi_gen.r.lrat (1 min)
python3 scripts/make_singles_aw0.py --lrat   # REQUIRED: 420 LRAT proofs into .lake/avg/ (2 min)
python3 scripts/make_singles_thr.py --lrat   # REQUIRED: 1,722 LRAT proofs into .lake/avg/ (about 15 CPU-min)
nice -n 10 taskset -c 2,3 lake build    # about 2 minutes for rounds 1-3 (Mathlib from the cache); the merged L5, Top, Lim files and ThmA take 97 s more from scratch on 4 cores (measured 29 Nov)
```

**Generated proof files that the build requires** (none is in git; `*.lrat` is git-ignored):
- `.lake/m1/*.lrat`, `.lake/m2/*` (rounds 2–3): `make_all_lrat.sh`, `make_m2_lrat.sh`;
- `.lake/census/phi_gen.r.lrat`: included by `Erdos811/Census/GenUnsat.lean` (`include_str`), so the module
  `Erdos811.Census.GenUnsat` and everything that imports it (`classB_complete`, the assembly) fails to build
  without it.  Made by `scripts/make_census_lrat.sh` from the clauses that Lean generates
  (`scripts/census_dump_cnf.lean`); md5 6217c72b4d08743e5a140355b124770b (deterministic);
- `.lake/avg/*.lrat`: `scripts/make_singles_aw0.py --lrat` (default target), `scripts/make_singles_thr.py --lrat`;
- `.lake/rd/*.lrat` (151 MB; `Erdos811/Cert/RowDichSingles/`, default target): `python3 scripts/rd_make.py --lrat`;
- `.lake/cov/*.lrat` (47 MB; `Erdos811/Cert/CoverSingles/`, default target): `python3 scripts/cov_make.py --lrat`;
- outside the default target: the cube batch proofs `.lake/cubes/` (`scripts/cube_driver.py`, deleted after each
  build, about 8 CPU-hours to regenerate) and lane L-LEAN-STD's `.lake/std/` (`scripts/std_driver.py`).

**Proof data stored in git, in `data/`** (no regeneration needed; `lake build` re-checks it all):
- `data/census/`: the class (b) lists that `Erdos811/Census/Data.lean` reads (lanes L-LEAN-Q, L-LEAN-G);
- `data/pp/`: P′ (from `lean_p/`): for each of the 171 cubes of record `rK.desc` (descriptors of the clause
  families) and `rK.lrat` (LRAT proof of an UNSAT core, ≤ 1.8 MB; 23.4 MB in all; `.gitignore` has
  `!lean/data/pp/*.lrat` for them), `measure.jsonl`; regenerated by `scripts/pp/run_all.sh` (about 52
  CPU-minutes; needs `lake build ppcube`);
- `data/qa/`: class (a) completeness (from `lean_qa/`): `records.txt` (737,157 records, 6.6 MB), `lrat/` (335
  deflated binary LRAT proofs, 29.6 MB, ≤ 615 KB each, `lrat/MD5SUMS`), `test/` (two corrupted proofs for
  `QA/Tests.lean`), `MD5SUMS`; regenerated by `python3 -I scripts/qa/mk_data.py`, `lake build qadump`,
  `scripts/qa/run_all.sh SCRATCH 0 2 & scripts/qa/run_all.sh SCRATCH 1 2` (about 20 min with 2 cores),
  `python3 -I scripts/qa/mk_certs.py` (all deterministic, md5s in the `MD5SUMS` files);
- `data/std/`: lane L-LEAN-STD's batch lists.

Build costs of the merged parts (29 Nov 2026, 2 cores, nice 10, Mathlib and the rest of `lean/` built):
P′ (`lake build Erdos811.Pprime.Axioms`) 131 s wall, peak 4.5 GB (`enumCheck_ok` 75 s, 171 checker modules
0.3–1.0 s each, 105 s in all); class (a) (the 335 certificate modules, `Bridge`, `Counts`, `Sound`, `Assembly`, `Complete`,
`Axioms`, `Tests`) about 430 s wall, peak 1.9 GB per certificate module and 4.5 GB for the Mathlib modules;
`Erdos811.Remaining.*` 27 s.  New build products about 480 MB (`.lake/build`).

**Cube batches** (`Erdos811/Cert/Cubes/`, outside the default target; Stage 2 of L-LEAN-G).
`python3 scripts/cube_driver.py list` writes `data/census/cube_batches.tsv` (the 216 certified batches whose
records are in `certifiedCubes`); `python3 scripts/cube_driver.py run -j 2` processes the batches not yet
recorded in `prover/lanes/LLEANG/batches.jsonl` (export from the lane's pool with md5 check, LRAT, the two
modules, `lake build` under the lock `.lake/cubes/build.lock`), deletes each batch's `.json`/`.lrat` after
the build and truncates its C file (the proof text is in the `.olean`; from batch 11 on the proof is
stored in the compact printable encoding of `Erdos811/LratZ.lean` (`scripts/lratz.c`, about 2.3 times
smaller), decoded by the native-code library `Erdos811Zip` and checked by `checkCubesZ` = `checkCubes` on
the decoded text; Lake does not track
`include_str` files, so the olean stays valid; a build from scratch must regenerate them, about 8
CPU-hours).  `touch .lake/cubes/STOP` stops it before the next batch.  `python3 scripts/cube_driver.py all`
then writes `Erdos811/Cert/Cubes/All.lean` (`lake build Erdos811.Cert.Cubes.All`), which proves
`certifiedCubes_excluded_of_covered` and, once all 216 batches are done, `classBCubesExcluded`.

For another plain certificate: `./scripts/make_lrat.sh CERT.json NAME`, then a file like
`Erdos811/Cert/Full.lean` with `checkCert` (no hypotheses), `checkCertH` (hypotheses on the table),
`checkCertZ` (one coverage word and one zero row) or, for six averaging instances, like
`Erdos811/Cert/AvgC3043.lean` with `checkCertAvg`.

For another batch of cubes of lane L-QC: `./scripts/make_cube_cert.sh TAG FIRST LAST [cq|cq2|cq3]` (settings
`KEYS`, `JOINS`, `CONDS` of the lane's engine from the environment; the printed md5 must equal `cert_md5` of
the batch in `prover/lanes/LQC/results_cert.jsonl`), `./scripts/make_cube_lrat.sh .lake/m2/cert_TAG_FIRST_LAST.json
cert_TAG_FIRST_LAST`, then `python3 scripts/mk_cube_lean.py TAG FIRST LAST DEPTH Module thmName "description"`.

Rule for new certificate files: put the checker run (`native_decide`) in a module that does not import
Mathlib (as `Cert/CubeEpD3Check.lean`); it then loads in a second and needs under 1 GB, where a module that
imports Mathlib needs 10 s of CPU and 4 GB of mapped oleans before it starts.

## Set-up from nothing (after a container restart)

Hosts used, all reachable through the session proxy on 28 Nov 2026: `elan.lean-lang.org` (installer script),
`github.com` (elan binary, git clone of Mathlib and its dependencies), `releases.lean-lang.org` and
`release-assets.githubusercontent.com` (toolchain tarball; the first redirects to the second),
`release.lean-lang.org` (toolchain index used by elan), `cache.mathlib.org` (prebuilt Mathlib).
No TLS or proxy setting has to be changed.

```bash
# 1. elan (skip if ~/.elan/bin/elan exists)
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH

# 2. toolchain: installed on demand from the file lean-toolchain
cd /home/user/erdos811-workspace/lean
lake --version            # downloads leanprover/lean4:v4.37.0-rc1 (about 3.4 GB unpacked) on first use

# 3. Mathlib sources and prebuilt cache (lake-manifest.json pins the commits)
lake update               # only if .lake/packages is missing: clones Mathlib and 8 dependencies
lake exe cache get        # downloads about 470 MB of .ltar files to ~/.cache/mathlib, unpacks to 7 GB

# 4. build (about 45 s with a warm disk cache; the first `import Mathlib` after a restart took 4 minutes
#    of disk reads on this machine)
nice -n 10 lake build
nice -n 10 lake build lratcheck      # the compiled LRAT checker
```

What was done in this session, and what was only probed. The machine already had elan 4.4.0, the toolchain
and a Lake project with a complete Mathlib cache at `/home/user/lean811/Erdos811` (made on 25 Nov). I did not
download them again: `lean/.lake/packages` is a hard-link copy (`cp -al`) of that directory, which costs no
disk space. `lake exe cache get` was run in `lean/` and reported "No files to download, already decompressed
9133 file(s)". The download routes were tested separately: the elan installer script (HTTP 200), the elan
binary and the toolchain tarball (first megabyte fetched through the redirects), a shallow `git clone` of
Mathlib at the tag (9 s), and one cache file fetched from `cache.mathlib.org` and compared byte for byte with
the local copy. A full `lake update` from an empty `.lake` was not run.

If `/home/user/lean811` is deleted, `lean/.lake` keeps working (hard links). Do not edit files under
`.lake/packages` in place: the two trees share them.

Do not build Mathlib from source. If `lake build` starts compiling Mathlib files, stop it and run
`lake exe cache get`.

## Proof of concept B: from a certificate to a Lean theorem

```bash
W=/tmp/pocb; mkdir -p $W; R=/home/user/erdos811-workspace
python3 - <<'EOF'
import json
J = json.load(open('/home/user/erdos811-workspace/prover/lanes/LQT/certs_sf/c2867_thi_AW_s00c0_none.json'))
J.pop('family_hyps', None)
json.dump(J, open('/tmp/pocb/c2867.json', 'w'))
EOF
python3 $R/prover/lanes/REF_31/r31_verify.py $W/c2867.json $W/c2867      # writes c2867.cnf (md5 c4d13c2a...)
$R/solvers/cadical/build/cadical -q $W/c2867.cnf $W/c2867.drat
$R/solvers/drat-trim/drat-trim $W/c2867.cnf $W/c2867.drat -L $W/c2867.lrat
python3 $R/lean/scripts/lrat_renumber.py 1028 $W/c2867.lrat $W/c2867.r.lrat   # 1028 = number of clauses
python3 $R/lean/scripts/mk_lrat_lean.py $W/c2867.cnf $W/c2867.r.lrat c2867_AW_s00c0 \
        $R/lean/Erdos811/Cert/C2867AWs00c0.lean
$R/lean/.lake/build/bin/lratcheck $W/c2867.cnf $W/c2867.r.lrat           # compiled check, no theorem
python3 $R/lean/scripts/mk_lrat_kernel.py $W/c2867.cnf $W/c2867.lrat c2867_AW_s00c0_kernel \
        $R/lean/Erdos811/Cert/C2867AWs00c0Kernel.lean                   # kernel-checked variant
```

The renumbering is needed because the checker of Lean core stores an added clause at the next free index
and ignores the identifier written in the proof, while `drat-trim -L` leaves gaps in the numbering.
`*.lrat` and `*.drat` are git-ignored in this repository; the generated Lean file embeds the proof text.
