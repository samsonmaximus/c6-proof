# L-LEAN-G report 1 (hand-back)

> Lead note (29 Nov 2026): saved verbatim from the lane's hand-back. The cube driver (PID 11067) keeps running
> after the hand-back and is now lead-owned; batch records in `batches.jsonl`. Lead verification is in the ledger.

## L-LEAN-G hand-back

**Summary.** Stage 1 is done and builds with no `sorry`. Stage 2 has its driver; 16 of the 216 batches were formalized when I stopped, and the run is still going in the background. Stage 3 is past the brief: 75 of the 352 sample classes are fully closed, and the high region (`t ≥ θλ`) is closed for the other 277.

I did not commit. Your snapshots `5aabf91` and `8ec90ae` caught my files mid-run, including partial `Cert/Cubes` modules and an older `All.lean` with 5 batches. Several files changed after them; the working tree is now the reference.

### The three Props (`lean/Erdos811/Census/Excluded.lean`, docstrings give the sources)
```lean
def Admissible (μ : Measure Ω) (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6) : Prop :=
  J.Finite ∧ (∀ w ∈ J, IsBalancedWord μ w) ∧ RainbowFree μ J ∧ Covering μ 6 J ∧ IsRecord μ J u v
def Excluded (R : Set Table) : Prop :=        -- Definition 4.6
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6), Admissible μ J u v → table μ u v ∉ R
def ExcludedFor (𝒢 : Set AvgTriple) (R : Set Table) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6), Admissible μ J u v → Averaging μ 𝒢 J →
      table μ u v ∉ R
def cubeTables (c : CubeRec) : Set Table := {D | Matches (tsupp D) c}
def suppTables (S : Finset Cell) : Set Table := {D | tsupp D = S}
def ClassBCubesExcluded : Prop := ∀ c ∈ certifiedCubes, Excluded (cubeTables c)   -- Thm 5.10, Prop 7.1
def ClassBSinglesExcluded (𝒢 : Set AvgTriple) : Prop :=                           -- Thms 5.3, 6.2, Prop 7.1
  (∀ S ∈ singlesFinite, Excluded (suppTables S)) ∧
    (∀ S ∈ singlesSample, ExcludedFor 𝒢 (suppTables S))
def ClassA (S : Finset Cell) : Prop :=
  (∃ a : Fin 6, (a, a) ∉ S) ∧ TotalSupport S ∧ ∀ k : Fin 20, ¬ S ⊆ scMask k
def ClassAExcluded (𝒢 : Set AvgTriple) : Prop :=                                  -- §7.1, Prop 7.1
  ∀ S : Finset Cell, ClassA S → ExcludedFor 𝒢 (suppTables S)
```
- **Implied by the certificates:** `cubeExcluded_of_batch` turns a batch theorem `CubeBatchExcludes d cubes` (any `d ≤ 6`) plus `cubeAgrees c cb = true` into `Excluded (cubeTables c)`. `excludedFor_of_checkAvgClass` and `excludedFor_of_checkAvgRegion` turn six averaging files into an exclusion.
- **Transport and covers:** `Excluded.gimg` and `ExcludedFor.gimg` carry an exclusion along `Γ`; `of_cover` and `ExcludedFor.of_thr_split` combine regions.
- **Sufficient for the assembly:** proved below.

### Assembly (`lean/Erdos811/Census/Assembly.lean`), verbatim
```lean
theorem no_record_of_parts {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢)
    (hcub : ClassBCubesExcluded) (hsin : ClassBSinglesExcluded 𝒢) (hA : ClassAExcluded 𝒢)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6) (hadm : Admissible μ J u v)
    (havg : Averaging μ 𝒢 J) : False
theorem qdet_of_parts_of_stable {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢) :
    ClassBCubesExcluded → ClassBSinglesExcluded 𝒢 → ClassAExcluded 𝒢 → Qdet 𝒢
theorem qdet_of_parts (base : List AvgTriple) :
    ClassBCubesExcluded → ClassBSinglesExcluded (Gstar base) → ClassAExcluded (Gstar base) →
      Qdet (Gstar base)
theorem erdos811_C6_of_parts (hP : Pprime) (hcub : ClassBCubesExcluded)
    (hsin : ClassBSinglesExcluded (Gstar avgBase)) (hA : ClassAExcluded (Gstar avgBase)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ
```
- `base` is a `List`, not a `Finset`, because `AvgTriple` has no `DecidableEq`.
- An `example` checks that the conclusion is `type_of% @erdos811_C6`.
- **`avgBase`, 9 base triples**, read from the 2,160 averaging files of record of the 352 sample classes by `scripts/avg_base.py`:
  - `(2, g_AW, 1/50)`: 2,112 files.
  - Eight functionals with κ = ℓ/6, ℓ = 57, 58, 32, 34, 30, 57, 31, 32, for classes 43443, 43458, 47639, 47640, 49934, 50129, 52146, 53192 (48 files).
  - All files are in the paper's form (c = 6, R = (6ℓ, 0, …)); κ is the largest value the test can show.
  - κ > 0 is proved by `avgBase_pos`.

### What is proved
- **Merge of `lean_q`:** now `Erdos811/Census/{Basic,Data,Gen,GenUnsat,Sound,ClassBInv,Complete}.lean`.
  - `maskSets`, `inB`, `inMask` and `Lrat` were verbatim copies (diff-checked) and are deleted.
  - `Cell` stays as `Census.Cell`; `Erdos811` had no `Cell` of its own.
  - `PhiB.lean` and `phi_b.cnf` were redundant and are not merged.
  - Data is in `lean/data/census/`. The script is `make_census_lrat.sh`; the regenerated proof has the same md5 (6217c72b…). The README states that the build requires this file.
  - `lean_q/` is untouched.
- **REF_50 items 1–4** (`Sym.lean`, `Census/Bridge.lean`):
  - Lemma 4.5, `Covering.mono`, Lemma 6.1, `averaging_image`, `averaging_perm`.
  - `Gstar` with `_finite`, `_pos`, `_stable`.
  - `supp_actPair : supp (γ(u,v)) = gimg γ (supp u v)`.
  - `totalSupport_supp`, `not_isSC_iff`, `matches_iff`.
  - `no_record_c10125_full` (`Cert/AvgC10125Full.lean`).
- **F3:** `checkCertAvg` is in `Engine/Cert.lean`, not `Avg.lean`, so I edited it there: `&& decide (0 < kn)`. In `Avg.lean` I adapted the spec lemma and added `kappa_pos_of_checkCertAvg`. The averaging `native_decide` checks re-ran and pass. `lean_p` has no copy of `Engine/*`.
- **Stage 3, singles:**
  - `aw0_excluded`: the 70 "AW alone" classes. 19 of them carry order hypotheses, removed through the stabiliser.
  - `avg_excluded`: the 5 classes closed by AW and an averaging functional, complete.
  - `hi_excluded : ∀ r ∈ hiRegions, ExcludedFor (Gstar avgBase) (thrRegion (maskSet r.1) [r.2])`: the `t ≥ θλ` region for all 282 non-AW0 classes.
  - All files have support equal to the canonical mask and σ = (0,0).

### Stage 2 (cubes)
- **Driver:** `scripts/cube_driver.py` with `list`, `run -j 2` (resumable) and `all`.
  - Each batch is exported with an md5 check against `results_cert`, then gets an LRAT, a Mathlib-free check module and a theorem module.
  - Builds are serialized by `flock` on `.lake/cubes/build.lock`.
  - After the build the `.json`/`.lrat` are deleted and the C file is truncated. Lake does not track `include_str` files; I tested that this triggers no rebuild.
- **Proof compression:** the ab20 proofs came out about 1.5× larger than projected, so from B009 on each proof is stored compressed.
  - `scripts/lratz.c` encodes it; `Erdos811/LratZ.lean` (`decodeLratZ`, `checkCubesZ`) decodes it in a new precompiled library `Erdos811Zip` in the lakefile. The engine library is unchanged, so nothing is rebuilt.
  - On `epD_3`, the decoded text equals the original exactly (checked by `native_decide`).
  - The encoding is 1.8–2.3× smaller. The decoder is untrusted: `checkCubesZ` is `checkCubes` on the decoded text.
- **Done, 16 batches, all OK:** B000 small 0..50, B001–B007 and B011 (ab20 0..1999), B008 six2 232..383, B009 fs 0..46, B010 unk 0..5, B031 rgl 0..0, B044 s6 60..89, B080 rg3 0..1, B111 epD_3 0..24. That covers all four designs.
  - Totals: 7,121 s wall, 4,976 s CPU, 3.57 GB of oleans.
  - Peak memory: drat-trim up to 2.3 GB; the build step (lake plus lean) up to 4.4 GB.
  - Longest check module: 142 s.
  - Per-batch records are in `prover/lanes/LLEANG/batches.jsonl`.
- **`Cert/Cubes/All.lean`** proves `certifiedCubes_excluded_of_covered`, and `cubeCovered_count` checks 1,344 of 7,129 records covered.
- **Remaining, 200 batches:** B012–B030, B032–B043, B045–B079, B081–B110, B112–B215 (names in `data/census/cube_batches.tsv`).
  - Projection: about 4 CPU-h and about 7 GB more of oleans; disk is now 15 GB free.
  - The driver is still running (PID 11067, log `.lake/cubes/driver2.out`). `touch lean/.lake/cubes/STOP` stops it; it stops on its own below 4 GB free.
  - When it has finished, `cube_driver.py all` adds `certifiedCubes_covered` (`native_decide`) and `classBCubesExcluded`.

### Axioms and counts
- **`#print axioms`:**
  - `erdos811_C6_of_parts`, `qdet_of_parts`, `classB_complete`: propext, Classical.choice, Quot.sound, `genClauses_unsat` and `maskImageOk_eq` (both `native_decide`).
  - `Excluded.gimg`, `cubeExcluded_of_batch`, `excludedFor_of_checkAvgRegion`: the three standard axioms only.
  - `aw0_excluded`: 70 `check_c<cls>`.
  - `excluded_of_cubeCovered`: one `check_b<idx>` per batch.
- **`sorry`:** one, the target `erdos811_C6`.
- **`axiom` declarations:** 0.
- **`native_decide` in the default target: 370.** That is 10 old, 2 census, 70 AW0, 1 data check (`aw0Masks_sample`), and 287 S(θ) (`check_hi*`, `check_lo*`). Each is listed in `Axioms.lean`.
- **Outside the default target:** one per cube batch, plus the count in `All.lean`.

### Files
- **Lean:**
  - `Sym` 232, `LratZ` 74.
  - `Census/`: Basic 119, Data 85, Gen 130, GenUnsat 19, Sound 286, ClassBInv 71, Complete 41, Bridge 173, Batch 39, Excluded 165, AvgBase 44, AvgBaseG 89, Assembly 108, AvgCheck 76, AvgSingle 257.
  - `Cert/AvgC10125Full` 43.
- **Generated:** `Cert/Singles/AW0Check` 1487, `AW0` 391, `ThrCheck0–5` about 6100, `Thr` 1500; `Cert/Cubes/B*.lean` and `All.lean`.
- **Scripts:** `avg_base.py` 151, `cube_driver.py` 419, `make_singles_aw0.py` 144, `make_singles_thr.py` 214, `lratz.c` 59, `census_dump_cnf.lean` 9, `make_census_lrat.sh` 19.
- **Edited:** `Erdos811.lean`, `Axioms.lean`, `Engine/Cert.lean`, `Engine/Avg.lean`, `lakefile.toml`, `README.md`, and the new `QDET_PLAN.md` (remaining statements with status).

### What remains (exact statements are in `lean/QDET_PLAN.md`)
- **Cubes:** `excludes_bNNN : CubeBatchExcludes d cubes_bNNN` for the 200 batches, then `classBCubesExcluded`.
- **277 sample classes, low region:** for each, `ExcludedFor (Gstar avgBase) (thrRegion (maskSet m) [(-50, -κ)])`, then `of_thr_split`.
  - 272 of them need the row-dichotomy pair (Prop. 5.6): a C1 checker and the hexagon step.
  - 5 (5103, 47639, 47640, 47651, 49934) need region covers.
- **82 finite singles:** `Excluded (suppTables S)`. 65 are row-dichotomy pairs, 12 region covers, and 5 others (stars, the matching via `no_record_matching` plus `gimg`, one 4-node instance).
- **`ClassAExcluded`:** entirely open.

### Doubts
- `native_decide` now also trusts the new decoder library, but only through the compiler, exactly as for the engine.
- A clean rebuild of the cube modules needs about 8 CPU-h to regenerate the proofs.
- `Thr.lean`'s 282-entry list needs `maxRecDepth`, which is set for that file only.
- Hypothesis orders of the files are matched exactly. Any file shape the generators did not expect fails an assert in the script rather than in Lean.
