# L-QD: the measure-coupled N-free engine and its results. Final report, 28 Nov 2026

## Lead notes (28 Nov, 02:03 UTC)
- **Refereed part:** Theorem S5 (pure 5-leaf star, centre absent) and the cut rule for coupled nodes: ref1 (REF_28).
- **Certified by the lane, not yet refereed:** S5c, S4, S3, S3c; the 2+2+2 matching support; J3+J3+(0,3),(3,0),(1,4),(4,1); the reproductions of L-QB's four results; 175 + 7 class (b) sample supports.
- **Lead checks:** the cut rule re-derived from DPROOF §2; the lane's fixed verifier re-run by the lead on S5c and S3 (md5 equal, UNSAT, DRAT VERIFIED); the lead's own word-level encoder on the S5 configuration at N = 30, 36, 42 (agrees); REF_28's verifier re-run on S5 (VERIFIED). The lead did not re-run the class (b) sample certificates.
- **Open named supports:** the 4-leaf star with centre present; J3+J3+(0,3),(3,0); sample supports 8, 23 (shape {4,1,1}; depth-1 feasible) and 55; 16 capped sample supports, mostly shape {4,2}. *Corrected 28 Nov after REF_29:* explicit words exist for sample supports 5, 8 and 16, not for 23; sample support 5 is the S3c support and is therefore certified.
- **Refereed since (REF_29, ref1 with the limits stated in `lanes/REF_29/REPORT.md`):** all 194 certificates of this lane. The depth-2 certificates concern five supports (16, 21, 22, 94, 197), not seven.
- **Class (b) at scale:** in the stratified sample of 200 non-forcing supports, 175 fall at depth 1 (95 of them only through the coupling) and 181 with depth 2. Forcing class (b) was not sampled. A symbolic cover is designed (DPROOF §7) but not built; renaming hypotheses do not fit cubes without order axioms.

---

## Lane report (verbatim hand-back)

# L-QD report: measure-coupled N-free engine, certified. 28 Nov 2026. Nothing committed.

## Headline
- **The coupled engine exists, with an independent verifier, and reproduces all four L-QB results as Certified.**
- **Pure stars are killed for all N, Certified:** 5-leaf (centre absent and present), 4-leaf (centre absent), 3-leaf (centre absent and present). Each is one certificate: one coverage word p, six conditional words q, and an ordering hypothesis on D obtained by renaming leaves.
- **The 4-leaf star with centre present is Open:** five single-subtree lemma variants are all FEASIBLE.
- **2+2+2 matching support: Certified** (two fully covered agreement rows with joint nodes, coupled through D). Replaces L-QB's Lemma R′.
- **J3+J3+(0,3),(3,0),(1,4),(4,1): Certified** at depth 1. **J3+J3+(0,3),(3,0): Open** (three designs stopped at 600 s).
- **Class (b) sample of 200:** 175 killed at depth 1 (one word per coverage cell, coupled through D), all 175 Certified. Of these, 95 need the coupling. With depth-2 designs and the matching certificate: 181 of 200.
- Every "Certified" below means: every cut and every automorphism image re-derived from integer multipliers by `dqverify.py`, CaDiCaL `s UNSATISFIABLE`, drat-trim `s VERIFIED`, header = file clause count, 0 unverified cuts. `DPROOF.md` is unrefereed except for the S5 part (REF_28).

Scope of every kill: *the named support S is not the support of the minimum-agreement non-sc pair of a covering RF family, for any N.* Nothing is claimed for supports with other cells.

## 1. Engine, verifier, soundness document
- `dq.py`: root D unknown (exact support, positive on S); coverage nodes; nodes conditional on the presence of the parent type; join nodes for words chosen on one row; RF on triples inside a node; min-agreement disjunction on pairs inside a node; one LP over all active nodes with exact marginal couplings; exact integer Farkas cuts.
- `dqverify.py`: no shared code. It checks that the instance is legal, rebuilds the CNF, re-derives every cut, applies every automorphism to the multipliers and verifies each image as an ordinary cut, then runs CaDiCaL + drat-trim.
- `DPROOF.md`: §1 instances and Lemma 1.1 (the configuration exists in every covering family); §2 the cut rule for coupled nodes with proof; §2b images; §3 the CNF and Theorem 3.2 (what UNSAT proves); §6 exact statements; §7 design of a symbolic cover.

**Your points 1 and 2 (after REF_28):**
- The verifier now re-derives every image from multipliers; the literal-wise image is only asserted equal. DPROOF §2/§2b corrected. Old records are in `results_dq_v1_sampled_images.jsonl`; `results_dq.jsonl` holds only runs with the fixed verifier. All certificates were re-verified.
- `wl.py` passes `--modelalllits=1` and checks the decoded model against the CNF.

**Format changes since the S5 certificate (for L-QR):**
- A cut may have c_λ > 0 with Z = 0; the rule is c_λ ≥ 0 and (Z > 0 or c_λ > 0).
- Optional `ghyps` / `gcl`: guarded facts on D with guards H_i and clauses H_i ∨ H_j for mutually negative facts. No certificate of record uses them.
- Automorphisms carry `hm`, a permutation of the hypotheses.

## 2. Target 1: L-QB's results, Certified
| Instance | Words | CNF | md5 |
|---|---|---|---|
| Lemma M (identity ∪ 4-cycle, cell (4,4;5)) | 1 | p cnf 174 957 | 9ea48e6d9b5c48cd1d4e8b4d83c33fe7 |
| Full 36 cells | 15 | p cnf 4950 28799 | c08e716dd567a2de088480ae8938a6e5 |
| Circulant {0,1,2,3}, 24 cells | 102 | p cnf 26316 150294 | 0085b3fc417357e5c61891c695174b2e |
| J3+J3+(0,3),(3,1) | 86 | p cnf 20124 114041 | 7022d0c0867cd104b5e7df7f379079bd |

## 3. Target 2: stars
Notation: n_l = D(0,l) = D(l,0) (line sums). "Subtree (d,c2)": p covers a (d,d)-row in colour c2; E = {1..5}∖{d,c2}; for g ∈ E and c3 ∈ E∖{g}, if a row of (u,v,p)-type (g,g,g) exists, q covers one in colour c3. Min-agreement on (u,p), (v,p), (u,q), (v,q), (p,q).

| Name | Support | Hypothesis after renaming | Subtree | CNF | md5 |
|---|---|---|---|---|---|
| S5 | diag(1..5) ∪ star(0;1..5), 15 cells | n_1, n_2 ≤ n_3, n_4, n_5 | (1,2) | p cnf 4266 43290 | dd3c55cbadeeaaa669b16331bec1e4af |
| S5c | S5 + (0,0), 16 cells | same | (1,2) | p cnf 4416 44296 | f2496c18186eae93ea4946c4b6f83aca |
| S4 | diag(1..5) ∪ star(0;1..4), 13 cells | n_1 ≤ n_2, n_3, n_4 | (5,1) | p cnf 3708 38974 | fd4127feec27c4d0f45bbbc5cea22098 |
| S3 | diag(1..5) ∪ star(0;1,2,3), 11 cells | n_1, n_2 ≤ n_3 | (1,2) | p cnf 3258 35714 | 8a51f1ba17505b6de04467bc3dfbf1b9 |
| S3c | S3 + (0,0), 12 cells | same | (1,2) | p cnf 3310 34947 | 842ee1dabfecc3b2077c1d68b640c41c |

- All five are Certified. S4 has a second certificate with subtree (1,5), md5 72017dbb….
- In S4 the colour 5 is not a leaf: p covers a pinned (5,5)-row in the colour of the smallest leaf. The S5-style choice (two smallest leaves) is FEASIBLE for 4 leaves.
- S3, S4, S5 are residual indices 3, 22, 45.

**Why coupling through D is needed (Evidence, engine with D fixed).** With D fixed the 20 subtrees decouple. On 17 leaf profiles the (1,2)-subtree of the 5-leaf star is infeasible exactly when n_1, n_2 ≤ min(n_3,n_4,n_5):
- infeasible: (1,1,1,1,1), (1,1,2,1,1), (1,1,2,2,1), (1,1,2,2,2), (1,1,3,3,3), (1,2,2,2,2);
- feasible: (2,1,1,1,1), (1,2,1,1,1), (3,1,…), (1,3,…), (2,2,1,1,1), (5,1,…), (1,5,…), (2,2,1,3,3), (3,2,2,2,2), (2,3,2,2,2), (2,1,1,2,2).

So one subtree alone never kills, and the lemma is sharp on these probes.

**Feasible side realised as words (Refuted (verified) as a lemma without the ordering hypothesis).**
- `words/S5_subtree12_n51111_N54.json` and `…n15111_N54.json`: u, v, p and all six q at N = 54, found by my word-level encoder.
- `words/sub_12_21111_N216.json`: n = (12,6,6,6,6), from the engine's LP via MILP. At this D the LP optimum is 1/33, so N ≥ 198 is needed.
- All three pass `wcheck.py`: balance, exact support, all 7 nodes exist, RF on 19 triples by row search, min-agreement on 20 pairs.
- The adversary's coverage words tie with (u,v) in agreement, and each brings its own centre colour.

**Word-level cross-checks (Evidence; `wl.py`, own encoder).**
- S5 instance UNSAT at N = 30, 36, 42 for all four ordering-satisfying profiles. I did not run N ≥ 48; REF_28 reports 65 profiles.
- Controls: SAT with only p; SAT without min-agreement at N = 30, 42; SAT with the hypothesis violated at N = 54. So the lemma needs both the min-agreement rule and the ordering.

**Negative results.**
- Full star tree (141 nodes) without hypotheses: UNKNOWN at 800 s; with order guards instead of renaming: UNKNOWN at 1,245 s (880 base cuts, all local). The renaming is what makes S5 cheap (140 s).
- 3-leaf star, subtree (4,5) (the two non-leaf colours): FEASIBLE.
- **4-leaf star with centre (14 cells, class (b)): Open.** FEASIBLE for subtree (5,1) and (1,5) with n_1 minimal, (1,2) with n_1,n_2 minimal, and both ratio cases at ratio 2. At D = (m; n) = (1; 5,5,5,10)/26 only subtree (1,2) is infeasible, so a cover of D-space may exist but I did not find it.

## 4. Target 3
- **Matching 2+2+2 (diag ∪ 05,50,14,41,23,32): Certified.** One (0,0)-row covered in colours 1..5 by five words chosen on that row, one (1,1)-row likewise, ten 4-word join nodes per row, the two rows coupled through D only. 31 nodes; p cnf 8668 91977; md5 75bd81b60f0239366fbdf9ea523075d3. No hypothesis on D.
- **J3+J3+(0,3),(3,0),(1,4),(4,1): Certified.** 94 words, depth 1; p cnf 23124 132003; md5 294b0224656fc907e52d7be06e7105d5.
- **J3+J3+(0,3),(3,0): Open.**
  - One (1,1) row group with joins: FEASIBLE (not realised as words).
  - All 86 cells at depth 1: UNKNOWN at 600 s, twice (211 joint cuts in the second run).
  - Depth 1 plus row groups (1,1), (4,4): UNKNOWN at 600 s.

## 5. Target 4
**Residual class (a):** handed to L-QR as instructed. I ran only the three pure stars.

**Class (b), stratified sample of 200** (`classb_sample200.json`, seed 811; strata are L-QB's shapes). Depth 1 = one word per coverage cell, coupled through D. Cap 45 s, then 140 s on the capped ones.

| Shape | Class | n | Killed, one word | Killed, coupled | FEASIBLE | Capped |
|---|---|---|---|---|---|---|
| 6 | b1 | 20 | 2 | 18 | 0 | 0 |
| 6 | b2 | 80 | 16 | 60 | 1 | 3 |
| 51 | b1 | 15 | 5 | 8 | 1 | 1 |
| 51 | b2 | 40 | 39 | 0 | 1 | 0 |
| 42 | b1 | 7 | 0 | 3 | 0 | 4 |
| 42 | b2 | 13 | 0 | 6 | 0 | 7 |
| 411 | b1 | 8 | 6 | 0 | 2 | 0 |
| 411 | b2 | 16 | 12 | 0 | 4 | 0 |
| 222 | b1 | 1 | 0 | 0 | 0 | 1 |
| all | | 200 | 80 | 95 | 9 | 16 |

- "One word" = a single 3-word node is already UNSAT. "Coupled" = joint cuts over several words through D were needed.
- All 175 depth-1 kills are Certified (`certs/classb_<i>_L1.json`).
- The connected shape {6} carries 85,157 of the 88,058 listed supports; there 96 of 100 die at depth 1, 78 of them only through the coupling.
- Shape {4,2} is the weak spot: 11 of 20 capped, none FEASIBLE.
- The {2,2,2} support is the matching support, Certified by the two-row-group design.

**Depth 2 on the 9 depth-1 FEASIBLE supports** (caps 120 s and 100 s):
- Row groups with joins (RG) kill 16, 22, 94, 197. Conditional (g,g,g) words (L2g) kill 21, 22, 197. All seven certificates VERIFIED.
- Still alive: 5, 8, 23 (all shape {4,1,1}; FEASIBLE under RG, capped under L2g) and 55 (capped under both).
- Three depth-1 FEASIBLE answers were realised as explicit words and brute-force checked: `words/classb_5_L1_N24.json`, `classb_8_L1_N36.json`, `classb_16_L1_N96.json` (56 to 64 words each).

## 6. Symbolic cover for class (b): design (DPROOF §7), not implemented
- **Yes, the cut clauses can be made valid for all supports.** Make the 36 cells Boolean variables, let level-1 nodes be conditional on their cell, evaluate g_0 on all 36 cells, and write the clause with: s(cell) for cells with g_0 > 0, ¬s(cell) for cells with ζ > 0 and for the base cells of the level-1 nodes used. The proof is the same identity; the coupling terms do not involve S.
- Kills become "F_univ ∧ S UNSAT", cubes are UNSAT cores over the 36 assumptions, the master is as in QPROOF §6b.
- **Renaming hypotheses do not fit a cube.** They must become guarded order facts plus all group images of the lemma cuts. Tested on S5 (`ordlift.py`): the 670 base cuts lift to 152,900 clauses. Without order axioms the CNF is SAT (the solver picks a non-transitive "order"). With transitivity and row = column clauses it is undecided after 300 s. By a case argument it should be UNSAT, but the solver must refute up to 20 copies of the S5 CNF. So order axioms are needed, and they are not yet part of the verified rule.
- **Cost:** a factor 36/|S| per node in LP and verifier; a universal depth-1 instance has 150 words. Fresh depth-1 coupled kills take 1 to 60 s today, and cuts would be shared across supports. The number of cubes is unknown: about 54% of the depth-1 kills in the sample need joint cuts, so the cubes will be longer than L-QH's 3-word cubes. About 10% of supports need depth 2.

## 7. Validation
- **Kill tests on L-QB's 116 families** (4 unbalanced ones padded to balanced):
  - (u,v) = first two words: 115 run; 112 FEASIBLE, 3 UNKNOWN, 0 INFEASIBLE; 36,228 cuts evaluated on the real words, 0 violated.
  - (u,v) = the minimum-agreement non-sc pair, rule on: 112 run before the time budget; 108 FEASIBLE, 4 UNKNOWN, 0 INFEASIBLE; 55,119 cuts, 0 violated.
  - Before padding, the 4 unbalanced worlds came out INFEASIBLE with one violated cut each, as they must: they are not balanced families.
  - The (u,v) pair of record is not at positions 0, 1 in those files; the second run fixes that.
- **Split families N = 12:** complete depth-1 design FEASIBLE 10/10, complete conditional depth-2 design 10/10, join designs 8/8.
- **Cut rule on real words:** the S5 certificate's cuts whose used hypotheses hold were evaluated on the three star word files: 2,685 to 2,853 clauses each, 0 violated.
- **Unverified cuts:** 4 float-only fallback clauses occurred in the first (discarded, UNKNOWN) full-tree run. Every certificate has 0.

## 8. Trade-offs and process
- Time caps: 45 s then 140 s for class (b) depth 1; 100 to 120 s for depth 2 on survivors; 600 s for J-types. "Capped" is not "resists".
- The sample is 200 of 88,058 non-forcing supports; forcing class (b) was not sampled.
- Fixed-D probes, word-level runs and the ordlift experiment are Evidence, not certificates.
- The engine changed during the session (symmetry handling, core shrinking, guarded facts). Every certificate of record was verified by the final verifier, whatever engine version produced it.
- Twice a short third process overlapped the two queues (regression tests under 40 s; one 300 s experiment).
- `certs/` is 87 MB (194 files); DRAT proofs are deleted after checking. Git shows some LQD files already tracked; I made no commits and modified no other lane.

## 9. Recommendations
1. Referee S5c, S4, S3, S3c and the matching certificate with REF_28's verifier; they have the same form as S5.
2. For the 4-leaf star with centre, search for the case split on D with the fixed-D probe (`stard.py`), then certify each case with `starcase.py`.
3. Give J3+J3+(0,3),(3,0) a longer run or a better joint-core finder; it is the only named support here still open.
4. Before building the symbolic cover, add the order axioms to the verified rule and test on S5 whether the lifted CNF closes.

## Files (`/home/user/erdos811-workspace/prover/lanes/LQD/`)
- **Core:** `dq.py`, `dqverify.py`, `DPROOF.md`, `results_dq.jsonl`, `certs/`
- **Stars:** `starlem.py`, `stard.py`, `starcase.py`, `starq.py`, `starq2.py`, `ordlift.py`
- **Other designs:** `t1.py`, `t3.py`, `gen.py`, `batch.py`, `scan2.py` (written, not run), `mksample.py`, `summ.py`
- **Validation:** `killtest.py`, `cutsem.py`, `wl.py`, `wl_star.py`, `wl_ctrl.py`, `wcheck.py`, `realise.py`, `real_sub.py`, `real_L1.py`, `verify_all.py`
- **Data:** `classb_sample200.json`, `classb_sample200_results.json`, `words/`, `data/` (run logs and probe results)
- **Scratch:** `/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/`
