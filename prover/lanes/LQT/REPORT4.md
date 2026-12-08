# L-QT round 4, final report (saved by the lead)

## Lead notes (28 Nov 2026, 19:07 UTC)
- **Taken into the record as certified by the lane, unrefereed:** Theorem 12.5: classes 47638, 47645, 54549, 250988 are excluded for every N by the row dichotomy on the cover by the two largest diagonal cells (27 certificate pairs). Proposition 12.4: partial ranges of the block parameter m for nine classes.
- **Lead checks:** (1) all 54 certificate files of the four classes re-verified with REF_31's verifier, CaDiCaL and drat-trim: md5 equal to the lane's record, UNSAT, VERIFIED, clause count = header, 54 of 54. (2) Sampled cover test with the lead's own script (201 tables per class, two seeds; vertices, edge points and interior points of the polytope of tables with that support): every table is carried into the hypothesis region of some pair by an element of the stabiliser of the support (colour permutations with or without the exchange of u and v); dropping any pair whose region is not empty leaves tables uncovered. The hypotheses of the two files of each pair are identical.
- **Already ref1 (REF_37):** Theorem 12.3 (the 75 hypothesis-free closures).
- **Open known survivors: 15** = 2867, 2868, 5103, 5104, 5405, 8493, 8494, 47639, 47640, 47647, 47650, 49934, 55976, 55977, 55979.
- **Coverage depth of every closure of this round: at most 3; no triangle-rule row.** So all of them are of the kinds the bridge transfers.
- PC job `pc_jobs/LQT_resist_pc/` (410 instances, worst case 514 CPU hours) is ready; the lane tested its smoke test and launcher here.
- Not done by the lane: task 3 (all rows complete at word level on star tables); the thresholded dichotomy has no instance to run on these classes.

---

L-QT, round 4, final report (row dichotomy as a general tool; scan of the open class (b) list; PC job).

RESULT IN ONE PARAGRAPH. Of the 95 classes with status OPEN in your consolidated list, 80 are now closed and 15 remain. 75 are closed by one hypothesis-free pair of row-dichotomy certificates each (Theorem 12.3, in your record since the interim). 4 more of shape {4,2} (47638, 47645, 54549, 250988) are closed in this last part by the row dichotomy on the cover by the two largest diagonal cells (Theorem 12.5, new). Class 10 is support 8, closed in round 2. No class is closed by the thresholded dichotomy or by the m-axis cover alone. All closures are "Certified, unrefereed": every certificate passed both verifiers. Open: 2867, 2868, 5103, 5104, 5405, 8493, 8494, 47639, 47640, 47647, 47650, 49934, 55976, 55977, 55979.

1. WHAT WAS DONE SINCE THE RESTART (your four points)

1a. Thresholded dichotomy (`nscheme3.py`, records `nscheme3.jsonl`): it cannot be started on any of the 19 classes. A scheme with two or more parameter sets needs a set with threshold at most 1/2, hence an infeasible C2 instance of the form "a word with colour c on a row of A_h that has colour q on at most half of A_q". I ran all 120 diagonal C2 instances at threshold 1/2 and at 1/3 (hypothesis-free with the order, 20 s each). The number of infeasible ones is 0 for each of the 18 classes of shape {4,2}, and 2 for class 2868 (both give the same forbidden pair, so there is no second set). No C1 instance was run. The verdicts of the non-infeasible C2 instances were not recorded (they are 2-node instances). These instances carry a mixed row with a D-part (a hypothesis on one word, not the triangle rule); none is part of a closure.

1b. m-axis cover for the 18 block classes (`ns_m.py`, `ns_m.jsonl`). On the block {i,j}, D(i,j) = D(j,i) = m and D(i,i) = D(j,j) = lambda - m, so "m >= (p/q) lambda" and "m <= (p/q) lambda" are hypotheses on the two cells (i,i), (i,j). The block transposition's order hypothesis D(i,i) >= D(j,j) holds with equality for every table, so it adds nothing. Diagonal scan on five intervals of width lambda/5 (trees none and T^{ac}, 15 s per instance, 80 s per interval). Closed ranges (Proposition 12.4, Certified partial results, 20 certificate pairs):
- 250988: m >= lambda/5.
- 8494: m >= 2 lambda/5, and the single value m = 3 lambda/10.
- 5104, 5405, 47638, 47640, 49934: m >= 3 lambda/5.
- 2867, 5103: m >= 4 lambda/5.
- No interval closes for 8493, 47639, 47645, 47647, 47650, 54549, 55976, 55977, 55979.
The low end of the axis is open for every class. Single values of m (250988 at 1/20, 1/10, 3/20; 8494 at 1/10, 1/5) stayed open in both modes, but the budgets were reached, so this is not final. A plain depth-1 instance (all first words, 59-63 nodes, `l1m.py`) on m-intervals was UNKNOWN wherever tried (20 s and 130 s): no information.

1c. Region cover by the two largest active diagonal cells, with the order inside each region (diagonal mode on every orbit of all 18 block classes; full mode on the open regions of 2867 and 2868).
**Theorem 12.5 (Certified, unrefereed): classes 47638, 47645, 54549 and 250988 are excluded for every N.** Every orbit of regions has a verified pair: 7, 6, 8 and 6 orbits, 27 pairs in all. 13 pairs need no tree and 14 use T^{ac}; 10 C1 files belong to regions that are contradictory with the support (one verified cut gives the empty clause). `ns_reg_table.py` recomputes the orbits from S and lists a class only if every orbit has a pair that passes both verifiers and the form check with the hypotheses of a pair of that orbit. Data: `ns_reg_closed.json`; table in TPROOF 12.7(d). The cover argument is that of TPROOF section 8 (round 2, not refereed); the orbit reduction uses colour permutations that fix S, with or without the exchange of u and v.
Regions still open for the other classes (orbit named by its first pair; "orbits" = number of orbits of the class):
- one open orbit: 8493 {2,5} (of 11), 8494 {1,2} (of 8), 47647 {1,4} (of 11), 47650 {0,5} (of 7), 55976 {0,5} (of 8), 55977 {0,5} (of 7);
- two: 2868 {2,3} {3,4} (of 7), 5103 {1,5} {2,5} (of 8), 5104 {1,5} {2,5} (of 11), 47640 {2,5} {4,5} (of 11), 49934 {1,5} {2,5} (of 8);
- three: 2867 {1,2} {1,3} {3,4} (of 5), 5405 {1,5} {2,4} {2,5} (of 8);
- four: 47639, 55979.
Second pass on open regions (`ns_comb.py`; full mode, and with "m <= theta lambda" where Proposition 12.4 covers the rest): 8494 {2,4} closes with m <= 2 lambda/5; 8494 {1,2}, 5104 {1,5}, 5104 {2,5}, 47647 {1,4}, 47650 {0,5} stay open at 100 s (diagonal) / 300 s (full) budgets, not final. The other open regions were not rerun: I stopped the queue to finish verification, the write-up and the PC job.

1d. Hypothesis-free status of the 15 open classes (final verdicts versus UNKNOWN):
- Diagonal mode, every C1 with T^{ac}: FEASIBLE (final) for all instances of 14 classes. Class 5103 has one instance UNKNOWN after 300 s and 3129 cuts (Z = A_5, a = 3, pair {0,1}).
- Full mode (off-diagonal cells, all r; 20 s per instance): complete, all FEASIBLE, for 2867, 2868, 47639, 47640, 47647, 47650, 49934, 55976, 55977. Not exhausted for 5103 (5 UNKNOWN, budget), 5104 (2 UNKNOWN), 5405 (1 UNKNOWN), 8493, 8494, 55979 (budget reached).
- Larger trees (T^{ac} + hand tree, all 30 conditional words) were tried only on 2867: UNKNOWN at 40-60 s.
Per-class numbers and one feasible table each: TPROOF 12.7(a), `ns_open.json`; every feasible table is in `nscheme2.jsonl`.

2. YOUR CONSTRAINT AND THE COVERAGE DEPTH
`ns_depth.py` read all 246 certificate files of the closures of record of this round (Theorem 11.2: 2 files; Theorem 12.3: 150; Theorem 12.5: 27 pairs; Proposition 12.4: 20 pairs). Every file has exactly one mixed row, a zero row (coefficients -1 on types, no D-part), and no join node. No triangle-rule row and no row with a D-part is used in any closure. Coverage depth (words of the parent node + words at one common row - 1): 2 for 144 files (all C2 files and C1 without tree), 3 for 102 files (C1 with T^{ac}). **Largest coverage depth: 3.** Proposition 12.2 itself uses the family through two coverage steps of depth 2 and one hexagon on (W, w', w) with W in {u, v}. Class 10's round-2 certificate `certs/s8_small_32_none.json` is a plain instance of 4 nodes, no mixed row, depth 3. No class of the list is closed only with the triangle rule; none of my closures of these classes uses it.

3. VERIFICATION AND CONTROLS
- Both verifiers on every closing file (`ns_verify.jsonl`): tqverify.py (s UNSATISFIABLE with drat-trim s VERIFIED, or the empty clause from one verified cut for contradictory regions; header = clause count) and REF_31's r31_verify.py + cadical --no-binary + drat-trim (s UNSATISFIABLE / s VERIFIED).
- Form check `ns_stmt.py` (no code shared with the scanner): each pair has exactly the form of Proposition 12.2, with hypotheses = order only, or region(d,c2) (+order), or those plus explicitly reported m-hypotheses. Rerun at the end with the final version: 75 of 75 pairs of Theorem 12.3 (46 without hypothesis, 29 with the order), 27 of 27 of Theorem 12.5. For the 20 pairs of Proposition 12.4, `ns_m_table.py` checks that the m-hypotheses in the files are exactly the stated interval.
- Negative controls (`ns_neg.jsonl`): on 9 files, deleting the zero row makes tqverify reject every copy; deleting the order makes it reject the 5 files that have one.
- Word-level controls (`val_ns.jsonl`, Evidence only): 432 instances at N = 18-42 on 146 files of Theorem 12.3, all UNSAT as the certificates say. Weak for C1: the tree without the zero row is already UNSAT on these small tables in 203 of 216 C1 cases. Not run for the pairs of Theorem 12.5 and Proposition 12.4; no table found for classes 3204, 8503 and 417.

4. DOCUMENT
`prover/lanes/LQT/TPROOF.md`, md5 2c8a71dd313bd34794250d518add979d. Sections 0-11 are byte-identical (prefix md5 57839e99da00be3f48912e9fb84afbea); 12.1-12.6 are byte-identical to the 14:15 version (prefix md5 d9de96976c25a3c0253d9b290f49cdef); the two star certificates are untouched (cea80117..., 14dfc7d9...). New: 12.7 (thresholds, m-axis with Proposition 12.4, region cover with Theorem 12.5, tables with md5 of every file), 12.8 (certificate kinds and coverage depth), 12.9 (status). Section 12.5 (written 14:15) has two stale sentences ("thresholded version not run", "not run" entries); 12.7 supersedes them.

5. PC JOB `pc_jobs/LQT_resist_pc/`
- `README.md` (style of LQC_cover_pc), `run_pc.sh N` (launcher, one worker per core), `jobs.jsonl` (410 independent instances in priority order, md5 565b58d6835b9064189e96d841c98bd8), `jobs_summary.txt`. Programs in `prover/lanes/LQT/`: `pc_worker.py` (run / one / smoke / verify), `pc_status.py`, `pc_make_jobs.py`.
- Job groups: A, 82 C1 instances with T^{ac} left UNKNOWN here (1 h cap); B, 45 full-mode scans of the open regions, also with m <= theta lambda where the upper range is closed (2 h); C, 118 instances with T^{ac} + hand tree in the open regions (1 h); D, 44 full-mode scans of low m-intervals (2 h); E/F, 59 hypothesis-free instances with the larger trees (1 h, 2 h); G, 62 UNKNOWN instances on m-intervals (1 h). Worst case 514 CPU hours if every instance reaches its cap (about 43 hours on 12 cores); the list can be cut anywhere. The thresholded dichotomy is not in the list because it has no instance to run (1a).
- Every INFEASIBLE C1 writes its certificate and the certificate of a partner C2 to `results/certs/`; a closing scan writes both files. Results go to per-worker `results/res_w<k>.jsonl`; resumable by job id.
- No absolute path in the job. The engine needs no environment variable; LQT_SC, CADICAL, DRATTRIM are read only for verification (`tqverify.py` now reads CADICAL / DRATTRIM from the environment and falls back to the cloud paths).
- Tested here: `pc_worker.py smoke` reproduces classes 62 and 63 (instances identical to the stored certificates, 23 and 190 cuts, four files UNSATISFIABLE / VERIFIED, "SMOKE OK"); one C1 job and one scan job run through `pc_worker.py one ID CAP` with short caps; `run_pc.sh 1` started a worker that was stopped after 45 s. The results directory was cleaned afterwards.
- Only plain coverage nodes and zero rows; no triangle-rule row.

6. NOT DONE, AND CORRECTIONS
- Task 3 of the original round 4 (all rows complete at word level on ten star tables) was not finished: only the table (1;1,1,1,1) is decided (UNSAT, verified). The queue was never restarted after the redirect.
- The region cover in full mode was run only for 2867 and 2868 and five regions of the second pass; the rest is in the PC list (group B).
- Corrections to interim 2: the classes of shape {6} closed among those that had resisted L-QC were 5 at that time (2841, 2842, 3088, 5409, 8230), not 8; every class that resisted the hypothesis-free scan has at least two leaves in the support graph (I wrote 22 of 25).
- New files this session: 498 certificates, 71 MB in total (largest single file under 8 MB), including certificates of closed regions of classes that are not closed. `nscheme2.jsonl` is 7 MB.
- `nscheme2.py` (environment override for log and certificate directory) and `ns_stmt.py` (m-hypotheses) were edited after the first 75 closures; the 75 pairs were rechecked with the final `ns_stmt.py` (above).
- Nothing here is refereed; no claim on Q' or #811 beyond the listed classes.
