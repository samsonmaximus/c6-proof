# L-LEAN-QA report 1 (hand-back)

> Lead note (29 Nov 2026): saved verbatim from the lane's hand-back. Lead verification (clean rebuild of `lean_qa/`) is in the ledger.

## L-LEAN-QA report: class (a) completeness proved in Lean

All three stages are done. In the new standalone project `lean_qa/`, these are proved:
- `classA_complete`
- `classA_forcing_complete`
- `classA_nonforcing_complete`

There is no `sorry` and no new `axiom`. `lake build` re-checks all 335 certificates from tracked data, prints the axioms and runs the negative tests. Nothing was committed. One thing you should know: your snapshot commits `59ef488`/`fc67f92` already picked up part of `lean_qa/` (162 files), and files changed after that snapshot.

### Statements proved (verbatim, `lean_qa/Erdos811/QA/Complete.lean`)
```lean
theorem classA_forcing_complete (S : Finset Cell) (hS : ClassA S) (hF : Forcing S) :
    ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA
theorem classA_nonforcing_complete (S : Finset Cell) (hS : ClassA S) (hF : ¬ Forcing S) :
    ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨ gimg g S ∈ namedQR
theorem classA_complete (S : Finset Cell) (hS : ClassA S) :
    (Forcing S ∧ ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA) ∨
    (¬ Forcing S ∧ ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨ gimg g S ∈ namedQR)
```

The definitions behind them (`Defs.lean`, `ClassA.lean`):
- **`ClassA`** is textually identical to `lean/Erdos811/Census/Excluded.lean`; `scripts/check_copies.sh` checks this.
- **`permCells σ`** is `univ.image (i ↦ (i, σ i))`.
- **`Forcing S`** is `∃ σ, (σ.cycleType = {3,3} ∨ σ.cycleType = {6}) ∧ permCells σ ⊆ S`.
- **`CubeA`** carries `idx`, `off` (standard cell off the diagonal), `level` and `cube : CubeRec`. Because of this, matching is stated as `Matches … c.cube` rather than `Matches … c`.
- **`Tab`** is `S1diag | S1off | M1 | M2diag | M2off`.
- **`nfRecords`** has type `List (Tab × Finset Cell)` and holds L-QA's standard images I_k.
- **`namedQD` / `namedQR`** hold the residue masks of `LQH/residue_final.json`, split L-QD / L-QR as in `REF_45/residue54_identity.json`.

`data_counts` (`Counts.lean`) proves the counts:
- `cubesA` = 355: 85 off-diagonal level 1, 235 diagonal level 1, 35 diagonal level 2.
- `listedA` = 179.
- `nfRecords` = 737,103: S1diag 666,006, S1off 69,909, M1 66, M2diag 1,116, M2off 6.
- `namedQD` = 3 and `namedQR` = 51.

`Assembly.lean` also has certificate-free forms, `forcing_complete_of` and `nonforcing_complete_of`, which take the unsatisfiability of the formulas as a hypothesis.

### Axioms and `native_decide` count (`prover/lanes/LLEANQA/axioms.txt`)
`classA_complete` depends on `propext`, `Classical.choice` and `Quot.sound`, plus **339** `native_decide` axioms:
- 335 certificate checks: `Cert.fb0_ok`, `Cert.fb1_ok`, `Cert.p000_ok` … `Cert.p332_ok`;
- `QA.gen_eq`: the Mathlib-free scope/LEX generators equal `Census.permCl`, `totCl`, `nscCl`, `lexCl`;
- `QA.tablesOk_eq`: cell maps against Γ (1440 × 36), the 720 permutation tables, NONF tables have cycle type (3,3) or (6), the base tables and their cycle types;
- `QA.dataOk_eq`: record data facts and counts;
- `Census.maskImageOk_eq`, from the copied `ClassBInv.lean`.

The forcing part alone needs 5 of these (fb0, fb1, gen_eq, tablesOk, maskImageOk); the non-forcing part needs 333 + 4. `Tests.lean` adds 9 more that the main theorems do not use, for 348 in the project.

Negative tests (`Tests.lean`, all pass):
- piece 100's proof with one byte changed is rejected;
- piece 100's proof cut in half is rejected;
- piece 101's proof is rejected for piece 100, and piece 100's for piece 101;
- fb0's proof is rejected for fb1, and fb1's for fb0;
- piece 1 with the record string shifted by one record is rejected;
- the 2 genuine checks (pieces 100 and 1) succeed.

### Stage 0: resource probe
Each probe is one module: Lean generates the clauses, the core LRAT checker runs, one `native_decide`.

| formula | format | wall | memory | .olean |
|---|---|---|---|---|
| p100 | text | 2.7 s | 0.87 GB | 0.49 MB |
| p100 | binary | 3.3 s | 0.88 GB | 0.34 MB |
| fb0 | text | 2.4 s | 0.91 GB | 3.1 MB |
| fb0 | binary | 3.0 s | 0.91 GB | 1.9 MB |
| p1 (largest piece) | text | 3.5 s | 0.98 GB | 14.9 MB |
| p1 (largest piece) | binary | 3.4 s | 0.95 GB | 9.2 MB |
| p100 / fb0 / p1 | deflated binary | 3.4 / 3.4 / 3.9 s | 1.9 GB | 0.08 / 0.94 / 0.50 MB |

All proofs together are 356 MB as text and 152 MB as binary, both too much to track. Deflate shrinks them about 5× (p1 goes from 6.2 MB to 324 KB), to **29.6 MB in total, at most 615 KB per file**.

**Decision:** the proofs are tracked as deflated binary in `lean_qa/data/lrat/*.z`.
- An elaborator, `include_latin1`, keeps one character per byte.
- A Lean DEFLATE decoder (`Inflate.lean`, after `puff.c`) unpacks them for core's binary LRAT parser.
- Soundness holds for any byte string (`dimacsUnsat_of_verifyBinZ`), so the decoder, the elaborator and the record decoder are not trusted.
- The cost: about 150 lines of decoding code, and 1.9 GB instead of 0.9 GB per Lean process, because the elaborator module imports `Lean`.

### Costs (`prover/lanes/LLEANQA/measure.jsonl`, `pipeline.jsonl`, `build_certs.jsonl`)
- **Clause lists.** Lean generates 32.9 M clauses in all.
- **Proofs.** CaDiCaL took 244 s and `drat-trim -L` 977 s in total; the slowest formula took 12.4 s. All 335 are UNSAT with 0 RAT steps.
- **Lean checks.** 335 modules, 2 in parallel: 13.5 min wall and 983 s CPU; the slowest module took 9.0 s, peak memory 1.9 GB.
- **Other modules.** Bridge 17 s, Counts 8.5 s, and the root (Certs, Assembly, Complete, Axioms) 11.7 s, at most 2.5 GB.
- **Build output.** The certificate .oleans total 48 MB. Mathlib was not rebuilt: `.lake/packages` is a hard-link copy (`cp -al`), as in `lean_p/`.
- **Determinism.** Rerunning the pipeline gives byte-identical .z files (checked on fb0, p1 and p100); md5s are in `data/lrat/MD5SUMS`.

### Cross-checks (not part of the proof)
- `scripts/cross_lqa.py` builds L-QA's formulas with its own `gen_phia` code. Comparing only the clauses over the 36 cell variables, Lean's and L-QA's are equal as sets for **all 335 formulas**. The distinct cube images (169,488 / 169,764) and listed images (549 / 1,788) match L-QA's counts.
- I recomputed the paper's §7.1 blocking counts (501,840 cube images, 227,070 listed images, 728,910 in all); they agree.

### Departures from L-QA's design, and why
1. **LEX encoding.** I used class (b)'s `lexCl` unchanged (54,036 variables, permutation variables in Mathlib's `permsOfList` order) rather than L-QA's encoding, so that `lexCl_sat`, `exists_lexLeader` and `lexLeader_min` are reused as they are. As a result, all 335 proofs were regenerated from Lean's own clause lists; L-QA's fb LRATs were not used.
2. **Forcing formulas.**
   - There is no FORCE clause; it is implied by the base units.
   - Images are not deduplicated, so the lists have 178,820 / 179,060 clauses.
   - Scope clauses satisfied by a base unit are dropped too.
   - Conjugacy to the base permutations comes from Mathlib's `isConj_iff_cycleType_eq`, so lemma A1 is not needed in its "↔ 160 σ" form.
3. **Record clauses.** Each record's blocking clause is built from (I_k, h_k) with the cell map of h_k, so the lex-leaders L_k are not stored and lemma B4 becomes a definition. The records are in `data/qa/records.txt` (6.6 MB), sorted by piece, and `nfRecords` is assembled from the per-piece slices.
4. **Named supports.** They are given by their residue masks, not by the list masks that L-QA's `nf.npz` holds for them; h was recomputed.
5. **`ClassA`.** It is a textual copy, because `Excluded.lean` imports the whole engine. On a merge, delete `QA/ClassA.lean` and import `Excluded`.

### Errors found
None in L-QA's data or encoding. All of the following were checked and hold:
- h_k·I_k = L_k for all 737,157 entries;
- the tree is complete and prefix-free, and its leaf counts match the data;
- every cube contains its standard literal and a negative diagonal literal;
- the tag and cube counts match the paper's §7.1;
- the 3 L-QD supports are stars as §7.1 describes them.

What remains unchecked is as in L-QA §6: the meaning of each exclusion (cube, batch and named certificates) and the forcing class count.

### Files (line counts)
All under `lean_qa/`:
- **Mathlib-free, precompiled:** `Erdos811/Lrat.lean` 78 (copy), `Erdos811/Masks.lean` 26 (copy), `QA/Inflate.lean` 124, `QA/Core.lean` 201, `QA/Tree.lean` 83 (generated), `QA/FData.lean` 378 (generated), `QA/Pieces.lean` 89.
- **Mathlib-free, not precompiled:** `QA/RecData.lean` 11, `QA/IncludeBytes.lean` 18, `QA/Cert/F0, F1, P000…P332` (about 15 lines each, generated), `QA/Certs.lean` 696 (generated).
- **With Mathlib:**
  - copies, byte-identical after an md5 header line: `Census/Basic.lean` 120, `Data.lean` 86, `Gen.lean` 131, `Sound.lean` 287, `ClassBInv.lean` 72;
  - new: `QA/ClassA.lean` 15, `Defs.lean` 79, `Bridge.lean` 73, `Counts.lean` 60, `Sound.lean` 248, `Assembly.lean` 112, `Complete.lean` 33, `Axioms.lean` 9, `Tests.lean` 38.
- **Executable:** `QADump.lean` 34 (`qadump`, writes the formulas as DIMACS for the solver).
- **Data (about 37 MB tracked):** `data/lrat/` (335 `.z` files and `MD5SUMS`), `data/qa/records.txt` and `MD5SUMS`, `data/census/` (0.7 MB, needed by the copied `Data.lean`), `data/test/`.
- **Scripts:** `mk_data.py`, `run_all.sh`, `make_lrat.sh`, `lrat_pack.py` (copy of L-QA's), `deflate.py`, `lat1.py`, `mk_certs.py`, `build_certs.sh`, `cross_lqa.py`, `check_copies.sh`, `meas.py`.
- **Plan:** `QA_PLAN.md` (statements, design, how to rebuild, costs, merge steps).

Elsewhere:
- `.gitignore` now has `lean_qa/.lake/`.
- Records are in `prover/lanes/LLEANQA/`: `measure.jsonl`, `pipeline.jsonl`, `build_certs.jsonl`, `cross_lqa.jsonl`, `cross_lqa_all.jsonl`, `axioms.txt`.

Nothing under `lean/`, `lean_p/` or `lean_q/` was edited.

