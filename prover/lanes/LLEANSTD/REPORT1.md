# L-LEAN-STD report 1 (hand-back)

> Lead note (29 Nov 2026): saved verbatim. The lane's remark that class (b) cover classes 1, 2, 3, 11, 12, 23 still need a cover lemma is out of date: L-LEAN-COV closed them (ledger 06:45 UTC).

## L-LEAN-STD report: class (a) is excluded in Lean, apart from the 51 L-QR supports and the merge of lean_qa

`ClassAExcluded (Gstar avgBase)` is now proved from two hypotheses:
- `hcomp`, which is word for word the statement of lean_qa's `classA_complete`, over the same constants;
- `hQR`, the 51 named L-QR supports.

Everything else is proved: Theorem 5.11 as an engine theorem, all 737,103 standard images, the 355 forcing cubes, the 179 listed supports, and the 3 L-QD stars. There is no `sorry` and no new `axiom`. Nothing was committed or pushed.

**Check this first:** while I worked, lane L-LEAN-MERGE started copying lean_qa into `lean/` (files with ctime 07:09 in `lean/Erdos811/QA/`, `data/qa/lrat`, `scripts/qa`). Its `lean/Erdos811/QA/Complete.lean` is byte-identical to lean_qa's. Once it builds in `lean/`, `hcomp` is discharged by `fun S hS => Erdos811.QA.classA_complete S hS`. I did not build or touch that lane's modules.

### Main statements (verbatim)
```lean
-- Erdos811/Std/Sound.lean  (Theorem 5.11; standard axioms only)
theorem batch3_of_check {a b c : Col} {rule : Bool} {pool lratz : String} {cubes : List (ℕ × ℕ)}
    (h : checkStd3 a b c rule pool cubes lratz = true) : CubeBatchExcludes 2 (cubesOf cubes)
theorem batch4_of_check {a b c1 c2 : Col} {rule : Bool} {pool lratz : String}
    {cubes : List (ℕ × ℕ)} (h : checkStd4 a b c1 c2 rule pool cubes lratz = true) :
    CubeBatchExcludes 3 (cubesOf cubes)
theorem excluded_supp_of_batch {d : ℕ} (hd : d ≤ 6) {L : List (ℕ × ℕ)}
    (hB : CubeBatchExcludes d (cubesOf L)) {p : ℕ × ℕ} (hp : p ∈ L) {S : Finset Cell}
    (hS : Matches S ⟨0, p.1, p.2⟩) : Excluded (suppTables S)
-- Erdos811/Std/ClassA.lean (standard axioms only)
theorem classAExcluded_of_complete {bs} (hbs : SoundBatches bs) (hrec : recsCheck bs = true)
    (hcub : cubesCheck bs = true) (hlist : listedCheck bs = true)
    (hQD : ∀ S ∈ namedQD, Excluded (suppTables S)) (hQR : ∀ S ∈ namedQR, Excluded (suppTables S))
    (hcomp : …statement of classA_complete…) (𝒢 : Set AvgTriple) : ClassAExcluded 𝒢
-- Erdos811/Cert/ClassA/All.lean, StarsQD.lean, Final.lean
theorem nfRecords_excluded : ∀ r ∈ nfRecords, Excluded (suppTables r.2)
theorem nfRecords_S1diag_excluded : ∀ r ∈ nfRecords, r.1 = .S1diag → Excluded (suppTables r.2)   -- likewise S1off, M1, M2diag, M2off
theorem cubesA_excluded : ∀ c ∈ cubesA, Excluded (cubeTables c.cube)
theorem listedA_excluded : ∀ S ∈ listedA, Excluded (suppTables S)
theorem namedQD_excluded : ∀ S ∈ namedQD, Excluded (suppTables S)
theorem classAExcluded_of_QR (hQR : ∀ S ∈ namedQR, Excluded (suppTables S))
    (hcomp : ∀ S : Finset Cell, ClassA S →
      (Forcing S ∧ ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA) ∨
      (¬ Forcing S ∧ ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨
        gimg g S ∈ namedQR)) :
    ClassAExcluded (Gstar avgBase)
```

### Axioms (`prover/lanes/LLEANSTD/axioms.txt`)
- **Soundness theorems** (`batch3/4_of_check`, `excluded_supp_of_batch`, `classAExcluded_of_complete`): `propext`, `Classical.choice`, `Quot.sound` only.
- **`classAExcluded_of_QR`**: those three plus 45 `native_decide` axioms:
  - 38 batch checks, `check_s000` … `check_s037`;
  - 3 star checks, `check_qd3`, `check_qd22`, `check_qd45`;
  - 3 coverage checks: `recs_all` (all 737,157 records), `cubes_all`, `listed_all`;
  - `namedQD_masks`.
- **Tests**: `Std/Test.lean` adds 7 more `native_decide`, used by no theorem.

Negative tests, all pass. A genuine 3-cube proof is accepted. It is rejected:
- with the rule of record off;
- with the other pool;
- at the other standard cell;
- with an extra split-compatible cube;
- with one byte changed;
- when truncated.

### Design
- **Theorem 5.11 as engine instances.** I did not write a new F_std encoder. The 3-word and 4-word standard instances are instances of the existing engine with the support left free (`Std/Check.lean`, no Mathlib, precompiled library `Erdos811Std`). Soundness is then exactly `Engine.no_record_of_checkBatch`, so almost no new proof was needed.
  - The cut vectors of record are translated: `y` becomes balance multipliers, `z₀` the requirement, `z(x,y)` a marginal to the root plus `ζ = z`, and `ω` the agreement multipliers.
  - For S1, S2 and the level-1 cubes (`rule = false`), the rule-of-record clauses are left out.
- **Cut pools of record** are in `lean/data/std/` (3.8 MB, `MD5SUMS`), all pinned by md5:
  - the 3-word pools match LQH's `cuts_md5` (f460f2d1…, e13fc4ce…);
  - the 4-word pools rebuild REF_45's batch CNF md5 for lines 7 and 15;
  - the forcing pools rebuild the three forcing cube-batch md5s (b5c59ce9…, b6172b50…, 716854f0…).
- **Cubes instead of single images.** `scripts/std_cubes.py` shrinks the failed assumptions of each image to a cube, using Lean's own clause set. The counts:

  | source | items | cubes |
  |---|---|---|
  | S1diag | 666,006 | 5,822 |
  | S1off | 69,909 | 2,682 |
  | M2diag | 1,116 | 187 |
  | M1 | 66 | 25 |
  | M2off | 6 | 5 |
  | forcing cubes of `cubesA` (taken as they are) | 355 | 355 |
  | listed supports, in standard position along their REF_24 row | 179 | 179 |
  | **total** | | **9,255 cubes in 38 batches** |

  - All 179 listed supports are refuted at level S2 (no rule) with the 4-word pools of record.
  - The matching of every record, cube and listed support against the batch cubes is done in Lean (`recsCheck`, `cubesCheck`, `listedCheck`, each one `native_decide`).
  - The listed supports are moved by a group element and checked with `decide (gimg … = maskSet img)` inside the `native_decide`.
- **The 3 L-QD stars** use the existing `RowDich.checkSingleRegion`: leaf hypotheses with order pairs, maximal image in the stabiliser. The certificates are the `starlem_*` files.
- **The lists are lean_qa's.** These are byte-identical copies, checked by `scripts/std_check_qa_copies.sh`:
  - `Erdos811/QA/{Inflate,Core,Tree,FData,Pieces,RecData}.lean`;
  - `data/qa/records.txt` (md5 ceb2b5fa…).

  `QA/Defs.lean` is lean_qa's with exactly the import change of lean_qa's merge plan (`QA.ClassA` replaced by `Census.Excluded`).

### Measured costs (`prover/lanes/LLEANSTD/batches.jsonl`, `stars.jsonl`, `covers.jsonl`)
- **Cube search:** 70 s in all.
- **Batches:**

  | step | total | max per batch |
  |---|---|---|
  | CaDiCaL | 47 s | |
  | drat-trim | 47 s | |
  | LRAT proofs | 437 MB text, 250 MB compact encoding (inside the `.olean`s) | |
  | Lean check modules | 133 s | 8.3 s |
  | theorem modules | 120 s | |
  | whole pipeline (one job) | 23 min wall | 4 GB RSS |

  `All.lean`, with the three coverage checks over 737,157 records, builds in 11 s.
- **Stars:** LRAT of 13 MB, 185 MB and 215 MB. The Lean checks took 10 s, 39 s and 47 s, with at most 1.6 GB.
- **Disk:**
  - `.olean`s under `Cert/ClassA`: 513 MB, of which 255 MB are the stars;
  - `.lake/std`: 49 MB;
  - tracked data added: 4.1 MB in `data/std` plus 6.6 MB `data/qa/records.txt`.

### Departures and trade-offs
1. **Not a literal F_std clause set.** The clause set is the engine's, so all proofs were regenerated from Lean's own clause sets.
   - Guards use `¬A 0 [a,b]`, so a cube does not need the standard cell.
   - A 4-word cut on a scope without `u` or without `v` sits on the four-word node, with `z₀` on the whole standard type. That gives a stronger clause, still valid.
2. **Rule-free (i) is not stated.** Theorem 5.11 (i) is only stated under `IsRecord`; `Admissible` includes it, so every `Excluded` statement holds.
3. **The 261 batches of record are not reused.** Their cut pools are; the new cubes are certified entirely in Lean. This confirms L-QA's doubt 6: proofs are about 8× smaller than the 3.7 GB of DRAT of record.
4. **Proofs are not tracked.** They are deleted after each build, as the class (b) cube driver does. If a module they import changes, regenerate with `python3 scripts/std_driver.py redo REASON IDX…` then `run` (about 25 min). For the same reason, only the light modules (`Std.Check`, `Pools`, `Sound`, `ClassA`, `Test`) are appended to `Erdos811.lean`; build everything with `lake build Erdos811.Std.Axioms`.
5. **Per-tag theorems are corollaries** of the global record check, not separate checks.

### Errors found
None in the paper or the lane documents. The supporting checks are in `validation.txt`:
- the pool and CNF md5s above match the records;
- the split-compatible masks are SAT for every formula (the formulas are not vacuous);
- QPROOF's statement that "all 179 are killed at S2" holds with the uni4 pools of record. REF_24 had certified them in its own L-TL encoding instead.

**One problem I caused and cleaned up.** I briefly added a precompiled root `Erdos811.Std.Cover` that imports `QA.Pieces`. One build then compiled Mathlib's C files into 17,709 shared objects (221 MB). I stopped it and deleted those objects. Two `importGraph` `.olean`s, `ImportGraph/Export/DotFile` and `Gexf`, were rebuilt by that build. The lead's batch builds were not disturbed. L-LEAN-MERGE should watch for this when it precompiles lean_qa's engine modules.

### Remaining, exactly
- **`hQR : ∀ S ∈ namedQR, Excluded (suppTables S)`**: 51 supports, 280 L-QR files (235 "hand", 32 "grow", 13 other).
  - **Per file, a `checkCertH` run.** The engine loads them: 6 sampled files gave LRAT from 0.1 KB to 10 MB, at most 138 s each for emit, solve and drat-trim (`qr_sample.txt`). Projected: about 1 GB of LRAT and about 10 min in Lean.
  - **Per support, a cover lemma.** Two parts:
    - the "act" part: every D ∈ 𝒟(S) satisfies H_act(d,c₂) for its two largest active diagonal entries, and Stab(S) maps that pair to one of the region pairs;
    - the "split" part: regions split by a linear form h into h ≥ 0 and −h ≥ 0 (the 90 multi-cell and 66 off-diagonal hypotheses).

    `excluded_thrRegion_of_core` does not cover this, because the transpositions do not fix S. The paper says the completeness of these covers is a claim of the files that it does not prove. Class (b)'s remaining `coverFiniteMasks` 1, 2, 3, 11, 12, 23 need the same lemma.
- **`hcomp`**: discharged by `classA_complete` once L-LEAN-MERGE lands it in `lean/`.

### Files (lines)
All new, under `lean/` unless stated:
- **Engine:**
  - `Erdos811/Std/Check.lean` 245, `Pools.lean` 23, `Sound.lean` 105, `ClassA.lean` 184, `Test.lean` 33, `Axioms.lean` 26;
  - `StdMain.lean` 66 (exe `stdengine`).
- **`Erdos811/Cert/ClassA/`:**
  - generated: `S000`–`S037` (`Check` about 26 lines, theorem about 18), `All.lean` 160, `StarQD{3,22,45}Check.lean` 26 each, `StarsQD.lean` 41;
  - hand-written: `Final.lean` 29.
- **Scripts:** `std_pools.py` 46, `std_cubes.py` 92, `std_driver.py` 311, `std_all.py` 122, `std_listed.py` 77, `std_stars.py` 95, `std_check_qa_copies.sh` 21.
- **Data:** `data/std/` (pools, `MD5SUMS`, `batches.tsv`, `cubes/s000–s037.txt`, `listed_gam.txt`, `test/`) and `data/qa/records.txt`.
- **Copies:** `Erdos811/QA/{Inflate 124, Core 201, Tree 83, FData 378, Pieces 89, RecData 11, Defs 79}.lean`.
- **Edited, appended only:**
  - `lakefile.toml`: library `Erdos811Std`, exe `stdengine`;
  - `Erdos811.lean`: 5 imports;
  - `QDET_PLAN.md`: a status section.
- **Records** in `prover/lanes/LLEANSTD/`: `batches.jsonl`, `covers.jsonl`, `stars.jsonl`, `axioms.txt`, `qr_sample.txt`, `validation.txt`.
