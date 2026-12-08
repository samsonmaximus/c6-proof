# L-QT round 5: hand-back (saved by the lead, 28 Nov 2026, 20:39 UTC)

## Lead notes (not part of the lane's report)
- **Lead check of Theorem 13.1** (`LEAD_PM/sf_check/`): (i) sampled cover test with hypotheses read from the certificate files: 900 tables per class, 0 uncovered for each of the 13 classes (`sf_cover.py`, `sf_cover.json`); (ii) every file named in `sf_closed.json` and every file the cover needs re-verified with REF_31's verifier, CaDiCaL and drat-trim: 136 of 136 (78 average-word, 40 plain, 18 averaging), md5 equal to the lane's (`sf_verify.py`); (iii) the 18 averaging files: by my own code the row is G(w) ≤ mean + κλ with κ > 0 as an identity of linear forms on balanced tables; (iv) the 40 plain files have no row with a D-part and no label.
- **Independent of the lane**, the lead's sweep (`LEAD_PM/aw_sweep/`) found that the average-word row alone closes 2867 and 2868 with no hypothesis on t and eight more classes on t ≥ 1.02λ; and a mixed-integer experiment (`LEAD_PM/hull/hull1.py`) excluded one table of class 47647 with t = λ at depth 1 by the barycentre condition.
- **Status:** certified, lead-checked, **not refereed**. The sample-family part (Lemma D of NOTE7, the average-word and averaging rows) is with the blind referee REF_41. The closures are statements about sample families; they do not enter (H)_N.
- The lane's item 8 (control on doubly balanced arrays) is a good idea and has not been run.

---

L-QT hand-back (round 5, items A, B and the sample-family work). Your last message (redirect to t <= 1.02 lambda) crossed with my results: by then the region t <= 2.04 lambda was already closed for all 13 classes, so there is nothing left to scan there.

**1. Main result (Certified for sample families only, unrefereed): all 13 classes that are open for finite families are closed for sample families.** Classes 2867, 2868, 5103, 5104, 5405, 47639, 47640, 47647, 47650, 49934, 55976, 55977, 55979. Statement and proof: TPROOF Theorem 13.1. List with every file: `prover/lanes/LQT/sf_closed.json`, built by `sf_table.py`, which lists a class only if every item below is verified and form-checked.
- **t >= 2.04 lambda:** the average word, six cases on cell (0,0), with the order. All six cases are INFEASIBLE for each of the 15 classes of the earlier list: 90 files `certs_sf/c<class>_thi_AW_s00c<c>_none.json`, 2 nodes each.
- **t <= 2.04 lambda, nine classes** (2867, 2868, 5104, 5405, 47647, 47650, 55976, 55977, 55979): one plain row-dichotomy pair with hypotheses order + t <= 2.04 lambda (zero rows only, no sample-family row); files `certs/c<class>_free_tlos_*`.
- **t <= 2.04 lambda, four classes, by the region cover:** orbits already closed for all t, plus:
  - 5103: orbit {1,5}, plain pair with t <= 2.04 lambda.
  - 47639: orbits {1,2} and {1,5}, plain pairs with t <= 2.04 lambda; orbit {2,5}, six averaging files.
  - 47640: orbit {4,5}, plain pair; orbit {2,5}, six averaging files.
  - 49934: orbit {2,5}, plain pair; orbit {1,5}, six averaging files.
- The three averaging functionals were found by the NOTE8 loop (item 4 below). Sample-family rows are used only in the t >= 2.04 part and in those three orbits; coverage depth 2 in those files.
- Verification: all 108 sample-family files (90 AW, 18 AVG) pass tqverify and REF_31's verifier (s UNSATISFIABLE / s VERIFIED) and the new form check `sf_stmt.py` (the D-part of the row is exactly the mean of the type part plus a positive multiple of lambda). The plain pairs pass both verifiers and `ns_stmt.py`, which now recognises the t-hypothesis. Each file has the field `family_hyps`; they are kept in `certs_sf/` (4.2 MB).
- Controls on 2867, 47647, 2868 (Evidence): the node without the AW row is FEASIBLE; with the row but the rule of record off it is FEASIBLE; the region t <= 2.04 lambda is non-empty; the AW cases are also INFEASIBLE without the order.

**2. Item A: PC job for the 350 new classes is ready.** After the README smoke test, from the repository root:
    ./pc_jobs/LQT_resist_pc/run_pc.sh 12 new
Progress: `python3 prover/lanes/LQT/pc_status.py new`; afterwards `python3 prover/lanes/LQT/pc_worker.py verify`. Job list `jobs_new.jsonl` (md5 d1910bc91e6fc739fe1fb928e5337971): one job per class, hypothesis-free scan (diagonal then full mode, trees none and T^{ac}), cap 15 minutes; results in `results/res_new_w<k>.jsonl`, separate from the first list. Tested here on class 3043 (145 s, not closed); the test files were removed.

**3. Item B: first job list.** 13 KILLED instances were imported (`pc_import.py`); all 26 files pass both verifiers and the form check. Classes 8493 and 8494 are closed for finite families, as you confirmed. As you asked, `ns_reg_closed.json` now has a field `completed_by_m_intervals` naming the Proposition 12.4 files for 8494 (intervals [2/5,3/5], [3/5,4/5], [4/5,1]), and TPROOF 12.10 says in bold that the 8 orbit pairs alone do not cover D-space. Open orbits for the 13 classes, without sample-family rows:
- 5103 {1,5}; 47647 {1,4}; 47650 {0,5}; 55976 {0,5}; 55977 {0,5}
- 5104 {1,5} {2,5}; 5405 {1,5} {2,5}; 47640 {2,5} {4,5}; 49934 {1,5} {2,5}; 2868 {2,3} {3,4}
- 2867 {1,2} {1,3} {3,4}; 47639 {1,2} {1,5} {2,5}; 55979 {0,5} {2,3} {2,5}

**4. NOTE8 loop (`bary.py`, records `bary.jsonl`).** The pool is the engine's FEASIBLE node measures of the six cases, each with its own table; a linear programme gives the functional of largest margin; it is rounded to integers and the engine is run with the row G(w) <= mean + E lambda/6, the mean written as an exact linear form in D.
- A box of +-0.002 lambda around one table of 47639 (t = 1.75 lambda): excluded after 9 iterations; that functional fails on the whole region.
- Loop run on the whole region (orbit hypotheses + order + t <= 2.04 lambda): one functional per region excludes it.

| class | orbit | iterations | pool | margin (units of max g) |
|---|---|---|---|---|
| 47639 | {2,5} | 49 | 289 | 0.60 |
| 49934 | {1,5} | 63 | 357 | 0.54 |
| 47640 | {2,5} | 64 | 359 | 0.60 |

- The outcome "U in the hull" never occurred, so there is no decomposition or word-type description to report, and the pair version B2 was not needed. I did not run the loop separately on tables with t <= 1.02 lambda: no feasible table is left in the scanned regions.

**5. Check of NOTE7 sections 1-2 and NOTE8 section 1.** No error found in the statements used. Remarks (TPROOF 13.1):
- The mass-coverage bound is 1/11, slightly better than the 1/12 stated.
- D(B1 x B2) = 2 lambda for same/same and for mixed/mixed modes, lambda for the two mixed cases.
- MC cannot be put on the word w of C1 relative to D(Z): in Theorem T4 it covers the class of type (Z, r) of (u, v, w'), whose mass has no lower bound. It is available for w' and for conditional words.
- One probabilistic row per word is respected everywhere.
- NOTE8 section 3: the case split on t is free, but a class closed for the minimum-agreement pair is not thereby closed for the maximum-agreement pair.

**6. Implementation and verifiers.** `sfam.py` has the MC rows (also on conditional nodes), the AW row, the one-sided variant, an optional second average word, and the t-hypotheses; `nscheme2.py` has an MC switch and the tokens tlo / thi. tqverify accepts all rows unchanged. REF_31's verifier accepts them as ordinary mixed rows but refuses a JSON with an unknown top-level field, so `ns_verify.py` hands it a copy without `family_hyps` (an annotation, not part of the instance). No verifier was changed.

**7. Text.** TPROOF.md, md5 ce42dd7a628db488910dd6bb1fec98a0; everything up to 12.9 is byte-identical to the round-4 file (prefix md5 2c8a71dd313bd34794250d518add979d). New: 12.10 (job-list results, 8493, 8494, the 8494 precision) and section 13 (statement of Lemma D used, the rows, six-case split, Theorem 13.1 with a table of files, the loop, a proposed control, what was not done).

**8. Proposed valid control (not run).** A doubly balanced N x M array (every row and column balanced) is a kernel with uniform measures; its columns satisfy the averaging rows exactly and are covering to every depth. Control: SAT search for a rainbow-free doubly balanced array containing a pair of record with table in a region excluded by a sample-family certificate.

**9. Not done.**
- The MC-only scans (L1, T^{ac}, dichotomy with MC): MC is implemented and verifier-tested on `certs/t13_*` but used in no closure.
- Trees below the average word; the one-sided average word; two independent average words.
- A t-split at 1.02 lambda: my split is at 2.04; your sweep shows 1.02 or no threshold works for several classes, which would simplify the statement.
- The control of item 8.
- Task 3 of round 4 is still open.

**10. One bug found and fixed before any report used it.** `ns_reg_table.py` briefly counted a pair carrying the t <= 2.04 lambda hypothesis as an unconditional orbit closure, which would have listed 5103 as closed for finite families; such pairs are now excluded there and handled only by `sf_table.py`. The current `ns_reg_closed.json` lists 8493, 8494, 47638, 47645, 54549, 250988.

Nothing here is refereed. The sample-family closures prove statements about sample families only and say nothing about (H)_N.
