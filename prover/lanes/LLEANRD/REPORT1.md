# L-LEAN-RD report 1 (hand-back)

> Lead note (29 Nov 2026): saved verbatim from the lane's hand-back; lead verification in the ledger.

## L-LEAN-RD hand-back

**Summary.** All four targets are done.
- **Row dichotomy:** paper Proposition 5.6 is now a Lean engine theorem, with a checker. Its soundness uses only the three standard axioms.
- **Sample classes:** all 272 classes whose low region is one row-dichotomy pair are closed, low region and full class.
- **Finite singles:** all 65 classes closed by one row-dichotomy pair are closed, and so are the 5 "others". That is 70 of the 82.
- **What is left for `ClassBSinglesExcluded (Gstar avgBase)`:** only the region covers, 5 sample classes and 12 finite ones.

No `sorry`, no `axiom`. Nothing committed. The cube driver was never touched; every build went through `flock … nice -n 10 taskset -c 2,3 timeout`.

### Statements proved, verbatim

`Erdos811/RowDich/Sound.lean`:
```lean
theorem exists_type_of_checkCertC1 … (h : checkCertC1 json lrat S H Z a F d = true)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6))
    (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J) (hcov : Covering μ d J)
    (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v)
    (w : Ω → Fin 6) (hw : w ∈ J) (hZ : 0 < μ.real {x | u x = Z.1 ∧ v x = Z.2 ∧ w x = a}) :
    ∃ τ ∈ F, 0 < μ.real {x | u x = τ.getD 0 0 ∧ v x = τ.getD 1 0 ∧ w x = τ.getD 2 0}
theorem no_record_of_checkDich … (h : checkDich j1 l1 j2 l2 S H T Z c r a F d = true) (hd : 3 ≤ d)
    (μ …) (J …) (hbal …) (hrf …) (hcov : Covering μ d J) (u v …) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v) : False
theorem excluded_thrRegion_of_core {m P T w H} (hok : orderOk m w P = true)
    (hH : hypsOk m H P T = true)
    (core : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6), Admissible μ J u v →
      (∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ cellsOfMask m) → (∀ t ∈ H, t.Holds μ u v) → False) :
    Excluded (thrRegion (maskSet m) T)
theorem excluded_of_checkDichRegion (h : checkDichRegion j1 l1 j2 l2 m H P T w Tc Z c r a F d = true)
    (hd : 3 ≤ d) (hd6 : d ≤ 6) : Excluded (thrRegion (maskSet m) T)
theorem excluded_of_checkSingleRegion (h : checkSingleRegion json lrat m H P T w d = true)
    (hd6 : d ≤ 6) : Excluded (thrRegion (maskSet m) T)
```
The same file also has:
- `excluded_supp_…` variants of the last two, for `T = []`, concluding `Excluded (suppTables (maskSet m))`;
- `leaf_table`;
- `cover_two` and `cover_three`.

`Erdos811/Cert/RowDichSingles/All.lean` and `Others.lean`:
```lean
theorem rdLo_s<cls> : Excluded (thrRegion (maskSet m) [(-50, -51)])          -- or (-50, -102); 272 of these
theorem rdSample_s<cls> : ExcludedFor (Gstar avgBase) (suppTables (maskSet m))
  -- = ExcludedFor.of_thr_split Cert.Singles.excludedHi_c<cls> (rdLo_s<cls>.excludedFor _)
theorem rdFinite_f<cls> : Excluded (suppTables (maskSet m))                    -- 65
theorem rdSample_excluded : ∀ m ∈ rdSampleMasks, ExcludedFor (Gstar avgBase) (suppTables (maskSet m))
theorem rdFinite_excluded : ∀ m ∈ rdFiniteMasks, Excluded (suppTables (maskSet m))
theorem other_excluded : ∀ m ∈ otherFiniteMasks, Excluded (suppTables (maskSet m))   -- classes 0, 10, 2839, 61, 47637
theorem singlesSample_excluded_of_rest
    (h : ∀ m ∈ coverSampleMasks, ExcludedFor (Gstar avgBase) (suppTables (maskSet m))) :
    ∀ S ∈ singlesSample, ExcludedFor (Gstar avgBase) (suppTables S)
theorem singlesFinite_excluded_of_rest
    (h : ∀ m ∈ coverFiniteMasks, Excluded (suppTables (maskSet m))) :
    ∀ S ∈ singlesFinite, Excluded (suppTables S)
theorem classBSinglesExcluded_of_rest
    (hS : ∀ m ∈ coverSampleMasks, ExcludedFor (Gstar avgBase) (suppTables (maskSet m)))
    (hF : ∀ m ∈ coverFiniteMasks, Excluded (suppTables (maskSet m))) :
    ClassBSinglesExcluded (Gstar avgBase)
```
- `singlesSample_split` (`native_decide`) checks the data: every mask of `singlesSample` is in one of aw0 (70), avg (5), rd (272) or cover (5).
- `singlesFinite_split` (`native_decide`) does the same for `singlesFinite`: rd (65), others (5), cover (12).

### The checker (`Erdos811/RowDich/Check.lean`, no Mathlib)
- **`checkCertC1`:**
  - support, positive cells and hypotheses as given;
  - coverage word 0 has base `[(0,Z.1),(1,Z.2)]` and colour `a`, and `W 1 = [0,1,wix 0]`;
  - `mrows = [zeroRow F]`, all types of length 3;
  - then the engine `check`.
  - Further coverage nodes, including conditional ones, are chosen by `exists_config_from` with `m0 = 1`.
- **`dichOk`, the hexagon step (d), type by type:** `[τ₀,x',c,r,a,τ₂].Nodup || [τ₁,y',c,r,a,τ₂].Nodup`.
- **`checkDich`:** `T ∈ S`, `dichOk`, the existing `checkCertZ` for (C2), and `checkCertC1`.
- **`checkDichRegion`:** `orderOk m w P` and `hypsOk m H P T`. `hypsOk` accepts three kinds of hypothesis:
  - order pairs (`diagHyp`);
  - thresholds (`thrHyp`);
  - **leaf hypotheses** (`leafHyp`) for a pair of `P` whose colours are leaves of the support (`leafOk`).
- **`checkSingleRegion`:** the same wrapper around `checkCertH`.
- Order hypotheses are removed as in `excludedFor_of_checkAvgRegion`, by taking the maximal image in the stabiliser. The proof is re-done for `Excluded` with a generic `core`.

**Negative tests** (`Erdos811/RowDich/Test.lean`, by `#guard`, which adds no axioms). The class-4275 pair is accepted. Each of these is rejected:
- a truncated LRAT for (C1), and for (C2);
- (C1) and (C2) swapped;
- `F` with one type missing;
- a wrong `a`, a wrong `r`, a wrong `T`;
- a wrong threshold (a larger region);
- a hypothesis outside `P` and `T`;
- an order pair whose swap does not fix `S`;
- a hexagon-failing type;
- depth 1;
- leaf hypotheses that are invalid (5 cases).

### `#print axioms` (full output in `prover/lanes/LLEANRD/axioms.out`)
- **Standard axioms only** (`[propext, Classical.choice, Quot.sound]`): `exists_type_of_checkCertC1`, `no_record_of_checkDich`, `leaf_table`, `excluded_thrRegion_of_core`, `excluded_of_checkDichRegion`, `excluded_supp_of_checkDichRegion`, `excluded_of_checkSingleRegion`, `excluded_supp_of_checkSingleRegion`.
- **Single class theorems:**
  - `rdLo_s4275`: + `check_s4275`.
  - `rdSample_s4275`: + `check_s4275` and `Cert.Singles.check_hi4275`.
  - `rdFinite_f62`: + `check_f62`.
  - `other_f0`: + `Cert.star12_check`.
  - `other_f47637`: + `Cert.t3_check`.
- **`classBSinglesExcluded_of_rest`:** 696 `native_decide` axioms. They are 272 `check_s`, 68 `check_f`, the 2 splits, `star12_check`, `t3_check`, 70 aw0 `check_c`, 277 `check_hi` and 5 `check_lo`.
- I could not append an `import` to `Axioms.lean`, so the audit lives in the new file `Erdos811/RowDich/Axioms.lean`. `Axioms.lean` got only an appended comment pointing to it.

### Counts
- **New `native_decide`: 342.**
  - 337 pairs: 272 sample (`check_s`) and 65 finite (`check_f`).
  - 3 others: `check_f10`, `check_f61`, `check_f2839`.
  - 2 data splits.
- **Classes covered:** 272 of 272, 65 of 65, 5 of 5.
- **Records against data:**
  - All md5s were checked against the lane records: `sf_closed_new.json` (263 classes), `sf_closed.json` (9), `ns_closures.json` (65), and the LAUD `named_closures` for the others. All match.
  - All file supports are the canonical mask, so `Excluded.gimg` was never needed.

### Files (line counts)
**Lean:**
- `Erdos811/RowDich/`: Check 94, Sound 373, Test 64, Axioms 30.
- `Erdos811/Cert/RowDichSingles/`:
  - Check0–7: 574 each; Check8: 252 (generated, 40 pairs per module);
  - All 2611 (generated);
  - Others 64, OthersCheck 43, OthersS5c 28.

**Scripts:**
- `rd_list.py` 130: pair extraction, md5 check, survey.
- `rd_make.py` 284: `--lrat`, `--lean`.
- `rd_build.py` 29: locked build with timing.
- `rd_lrat_kissat.sh` 18.

**Edits to existing files:**
- `Erdos811.lean`: 5 imports appended.
- `Axioms.lean`: comment appended.
- `QDET_PLAN.md`: two status rows changed and a section added.

**Records** in `prover/lanes/LLEANRD/`: `pairs.json`, `lrat.jsonl`, `lrat_md5.json` (678 files), `others.json`, `builds.jsonl`, `axioms.out`.

### Measured costs
- **LRAT for the 337 pairs:** 671 new files in 416 s wall with 2 jobs, 55 MB in total, largest 3.2 MB, all via `make_lrat.sh` (CaDiCaL).
- **Check modules:** the 9 modules build in 4–25 s each, about 76 s in all, peak RSS 0.78 GB.
- **`OthersS5c`:** 116 s, 1.1 GB.
- **`All`:** 9 s, with a Mathlib-import peak of 4.3 GB.
- **Disk:** `.lake/rd` 151 MB, oleans 228 MB, IR 26 MB after emptying my check modules' `.c` files (as the driver does). `lake build --no-build Erdos811` still reports everything up to date. About 0.4 GB in all. Free disk is now 11 GB.

### Departures and trade-offs
1. **`dichOk` checks the hexagon per type** instead of rebuilding the paper's F from the u/v-side pairs. This is exactly what step (d) uses, and it is weaker than the paper's description, which implies it. I also checked in Python that F′ = F in all 337 pairs and that the side counts match the paper: 61 both sides, 3 u-only, 1 v-only for the finite pairs, and all 272 sample pairs with both sides.
2. **Leaf hypotheses (stars 0, 2839, 61).** The files order the off-diagonal cells `D(0,j) ≥ D(0,i)` and `D(j,0) ≥ D(i,0)`. On a star support the line sums give `D(0,x) = D(x,0) = λ − D(x,x)` (`leaf_table`). So these hypotheses become diagonal orders and are removed by the same maximal-image argument. The paper only calls this "ordering hypotheses on the leaves".
3. **S5c LRAT:** the CaDiCaL proof gives a 297 MB LRAT; kissat (`--no-binary`) gives 95 MB. I used kissat (`rd_lrat_kissat.sh`, md5 841690ba…). The compiled check takes about 112 s.
4. **Reused existing checks:**
   - Class 0 uses the existing `Cert.star12_check`. `cellsOfMask m = star12Support`, `orderOk` and `hypsOk` are proved by kernel `decide`.
   - Class 47637 uses `no_record_matching` (`t3_check`), with membership in the mask by `decide`.
5. **Coverage depth:** all checker runs use d = 6.
6. **Hypothesis order:** the files list hypotheses in arbitrary order, thresholds sometimes first. So `H` is passed in the file's order and only checked for membership in P or T.

### Errors found
None in the paper or the lane documents. These counts all match the data:
- 272 = 200 at θ = 1.02 plus 72 at θ = 2.04;
- 263 + 9 classes;
- 38 finite pairs without hypotheses and 27 with order hypotheses only;
- "all 272 pairs have both sides defined";
- F′ = F.

A minor plan inaccuracy: `sf_closed_new.json` lists 272 `AW+pair` entries, but only 263 of them are in `singles_sample`. The other 9 sample classes come from `sf_closed.json`.

### Exact remaining statements (region covers)
```lean
∀ m ∈ coverSampleMasks, ExcludedFor (Gstar avgBase) (suppTables (maskSet m))
  -- 5103, 47639, 47640, 47651, 49934; hi region done, so it suffices:
  -- ExcludedFor (Gstar avgBase) (thrRegion (maskSet m) [(-50, -102)])  + ExcludedFor.of_thr_split
∀ m ∈ coverFiniteMasks, Excluded (suppTables (maskSet m))
  -- 1, 2, 3, 11, 12, 23 (LQR REPORT3 §4, b1000xx_* trees of conditional words);
  -- 8493, 8494, 47638, 47645, 54549, 250988 (LQT/ns_reg_closed.json, pairs on regions; 8494 also bounds on a single cell)
```
Then `classBSinglesExcluded_of_rest` gives `ClassBSinglesExcluded (Gstar avgBase)`.

**What the covers need** (files in `sf_closed.json` `lo.orbits` and `ns_reg_closed.json`):
- **Regions:** the regions are `region(i,j)` = `{D(i,i), D(j,j) ≥ D(c,c) for c ∉ {i,j}}`, one per orbit of pairs of diagonal cells under Stab(S), sometimes "+order".
- **What each region is closed by:**
  - most regions: a pair "all t", which is `checkDichRegion` with these diagonal hypotheses;
  - some regions: a pair "with t ≤ 2.04λ";
  - one region in each of 47639, 47640, 49934: six averaging files (`checkAvgRegion`-style, `ExcludedFor`).
- **Missing pieces:**
  - a cover lemma: every D ∈ 𝒟(S) has a top pair {p,q}, and some γ ∈ Stab(S) maps {p,q} to a listed orbit representative (a finite, decidable check over the 720 permutations);
  - `hypsOk` extended to the region hypotheses `D(i,i) − D(c,c) ≥ 0`, which are not swap-derived, plus the "+order" pairs inside the region via the maximal image over Stab(S) ∩ Stab({i,j});
  - for 8494, single-cell bounds; for the LQR covers, their own region shapes.
- The paper says the completeness of these covers is a claim of the files, re-derived by referees.

### Doubts
- `native_decide` trusts the compiled engine as before. The interpreted wrappers (`checkDichRegion`, `checkCertC1`) call the precompiled `loadCert` and `check`.
- The default target now needs `.lake/rd/*.lrat`, which are regenerated by `rd_make.py --lrat` and `rd_lrat_kissat.sh`. This is not noted in `lean/README.md`, which I was not allowed to edit.

