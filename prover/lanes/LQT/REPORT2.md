# L-QT round 2 report (saved by the lead)

## Lead notes (28 Nov 2026, 07:50 UTC)
- **Status: certified by the lane, unrefereed.** TPROOF sections 7 to 9 are new and unrefereed (sections 0 to 6 are ref1, REF_31).
- **Results:** sample supports 8 and 23 are excluded entirely. Support 55 is open (three regions). The 4-leaf star with centre is open for n > 0.65λ: every depth-2 design is feasible there, including five words on the centre rows with up to 156 nodes.
- **Lead check, independent of the lane's two verifiers:** REF_29's verifier accepts the hypothesis-free certificate for support 8 (`certs/s8_small_32_none.json`, the empty triangle fields stripped): 800 cuts and 2,346 images re-derived, `p cnf 1136 12618` (the count L-QR's verifier also gives), CaDiCaL UNSAT, drat-trim VERIFIED. This one certificate needs no cover and no renaming, so support 8 rests on it alone. Support 23's four certificates and its cover argument were not checked by the lead.
- **Reading:** supports 8 and 23 fall to a 4-node tree built on the two pinned colours. The star with centre has one pinned colour only and resists everything bounded that has been tried. It is now the single named pattern with no route.

---

# L-QT round-2 report (28 Nov 2026)

Lane directory: `/home/user/erdos811-workspace/prover/lanes/LQT/`. Nothing below is refereed. TPROOF sections 7 to 9 are new in this round. No git command was run and no other lane's file was edited.

## 1. Outcome

- **Support 8 is excluded entirely (Certified).** For every N, no covering family without rainbow hexagon has a minimum-agreement non-split-compatible pair (u, v) whose pair matrix has support 8. There are three independent certificate routes; the simplest is one 4-node certificate with no hypothesis on D, no region cover and no renaming.
- **Support 23 is excluded entirely (Certified)**, by four regional certificates (two of the regions are empty) and a cover argument using one symmetry.
- **Support 55 is not excluded (Open).** Three regions carry all of its D-space and none was closed; the feasible points are given in section 4.
- **4-leaf star with centre, n > 0.65λ: still Open.** Every depth-2 design I tried is feasible there, including the design you asked for with requirement words on the centre rows.
- **Your transfer test: FEASIBLE at θ = 1/1000, 1/200 and 1/50** (sent to you as an interim message; repeated in section 6).
- Task 3 (thresholds linear in D) is implemented, proved and demonstrated, with no gain in region so far. Task 1 (defect classes) was measured for design `one` at the support-8 failing point only, and does not bite there.

All new certificates were checked by two verifiers: my `tqverify.py` and L-QR's `rverify.py`, run unchanged. The second shares no code with the engine or with my verifier. Both rely on the same written cut rule (DPROOF sections 1 to 3).

## 2. Terms

- **λ** = N/6. **D** is the 6×6 pair matrix of (u, v), with all line sums λ. **A_g** is the set of rows where u = v = g.
- A colour g is **pinned** in a support S if (g,g) is the only cell of S in row g and column g; otherwise it is **active**.
- **T(d,c₂)**: a word p has colour c₂ on a row of A_d, which must exist by the covering condition. Below it sit 12 conditional requirements: for every g outside {d,c₂} and every c₃ outside {d,c₂,g}, if p has colour g on a row of A_g, some word has colour c₃ on one such row.
- **T°(d,c₂)** (4 nodes): the same word p with only two of those 12 requirements, namely the ones for the two pinned colours a, b ("if p has colour a on a row of A_a, some word has colour b on one such row", and the same with a and b exchanged). It is defined for supports with exactly two pinned colours.
- **H(d,c₂)**: the hypothesis that D(d,d) and D(c₂,c₂) are the two largest diagonal cells among the active colours.
- **FEASIBLE** means the engine's linear programme has a real-valued solution; it is not a family of words. **UNKNOWN** means the time cap was reached with neither answer.

## 3. Supports 8 and 23

### 3.1 Support 8

Support 8 is the diagonal plus (0,1),(1,0),(0,3),(3,0),(1,2),(2,1); colours 4 and 5 are pinned. Write a = D(1,2), b = D(0,3), c = D(0,1).

**Route A: one certificate, no hypotheses (TPROOF Proposition 9.3).**
- File `certs/s8_small_32_none.json`, md5 f3fd89d12ac2713d60fc12059f294ebb. Instance T°(3,2), 4 nodes, 800 cuts.
- `tqverify.py`: p cnf 1136 12834, CNF md5 810eff435d3549bb47b08760946859e5, s UNSATISFIABLE, s VERIFIED, clause count equals header.
- `rverify.py`: p cnf 1136 12618, CNF md5 b97b51508cc4f345f0e9ce4c17eacb1c, s UNSATISFIABLE, s VERIFIED.
- Because the file has no hypothesis on D, the statement needs no cover argument and no symmetry.

**Route B: two 14-node certificates and a cover (TPROOF Proposition 9.1).**

| Region | Instance | File | md5 | Header (tqverify) | Cuts |
|---|---|---|---|---|---|
| X: D(3,3) ≥ D(1,1) and D(2,2) ≥ D(0,0) | T(3,2) | `s8_X_grow_32.json` | a3690afc298de32b8186c1829bd9cd58 | p cnf 6825 71043 | 2963 |
| Y: D(1,1) ≥ D(3,3) | T(2,1) | `s8_Y_grow_21.json` | 2a920e1c9ecf671f78b3c0bcb1aac0f9 | p cnf 6927 76586 | 4234 |

- Cover argument: let Z = {D(0,0) ≥ D(2,2)}. If D is in neither Y nor Z, then D(3,3) > D(1,1) and D(2,2) > D(0,0), so D is in X.
- Z is the image of Y under renaming all words by π = (0 1)(2 3). π maps support 8 onto itself, and u, v are not exchanged. Renaming the whole family keeps the global minimum-agreement pair (Lemma 2.1 of `LQR/RPROOF_head.md`).
- In the coordinates above, Y = {a + c ≤ b}, Z = {b + c ≤ a}, X = {|a − b| ≤ c}.
- Cover file `certs/s8_all.cover.json`; `tqcover.py` verdict ALL REGIONS CERTIFIED. `rverify.py` gives s UNSATISFIABLE / s VERIFIED for both files.

**Route C:** the four regions H(d,c₂) with T°, one per orbit of pairs of active colours (files `s8_small_{10,20,30,32}_diag.json`), all verified twice.

### 3.2 Support 23

Support 23 is the diagonal plus (0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2); colours 4 and 5 are pinned. Its stabiliser is generated by (4 5) and by "rename with (1 2) and exchange u and v".

| Orbit of pairs | Instance | File | md5 | Check |
|---|---|---|---|---|
| {0,1} ~ {0,2} | T(1,0) | `s23_diag_10.json` | b4b866299cacd34ce9cd2cff6112d991 | empty clause from a verified cut |
| {0,3} | T(3,0) | `s23_diag_30.json` | 51bfee036b04ea9894af654babda71bf | empty clause from a verified cut |
| {1,2} | T(2,1) | `s23_diag_21.json` | 7fc168964f0ca39c7d262cbe256c9d4e | p cnf 6893 66498, UNSAT, VERIFIED |
| {1,3} ~ {2,3} | T(3,1) | `s23_diag_31.json` | 4ab5a8cfcec5ffb944b46e1e55b78f35 | p cnf 7096 68178, UNSAT, VERIFIED |

- Cover argument (TPROOF Propositions 8.2 and 9.2): the two largest active diagonal cells of D sit at some pair {d′,c₂′}. If that pair is one of the four certified ones, D satisfies that file's hypotheses. Otherwise it is {0,2} or {2,3}, and the symmetry ((1 2), exchange u and v) moves it to {0,1} or {1,3}.
- The first two regions are empty. I also show this by hand in TPROOF 9.2: D(0,0) < D(3,3) always, and D(0,0) ≥ D(1,1) is impossible.
- Cover file `certs/s23_diag.cover.json`: ALL REGIONS CERTIFIED. `rverify.py` confirms all four files.
- A second, independent set with T° (`s23_small_{10,30,21,31}_diag.json`) is also verified twice.
- No hypothesis-free T° works on support 23: eight level-1 choices were all FEASIBLE in about 1 s.

### 3.3 Controls (Evidence that the certificates do not prove too much)

- **L-QD's N = 36 words for support 8** (D₀ with a = 1, b = 1, c = 4), using `val_s8words.py`:
  - D₀ lies in X and not in Y.
  - The depth-1 instance alone (root plus p) at D₀ is FEASIBLE for the X file and for the route-A file.
  - Every cut that involves only the root and p is true on the stored words: 262 cuts for the X file, 170 for the route-A file.
  - So nothing excludes D₀ at depth 1; all these certificates are depth 2.
- **Semantic test of cut clauses** (`cutsem_lp.py`, independent of the multipliers). All sampled clauses are valid. Releasing one literal makes many of them invalid, so the test has teeth:

| File | Clauses sampled | Invalid with one literal released |
|---|---|---|
| `s8_X_grow_32` | 150 | 79 |
| `s8_Y_grow_21` | 150 | 92 |
| `s8_small_32_none` | 75 | 30 |
| `s23_diag_21` | 75 | 33 |
| `s23_diag_31` | 75 | 37 |

- **Word-level cross-check at small N** (`val_wl.py`, using L-QD's encoder `wl.py`):
  - Support 8, 14-node files: the whole configuration is UNSAT at N = 18 (X), N = 24 (Y) and N = 36 (X twice, Y once).
  - Support 8, route-A file: UNSAT at N = 36 for one matrix in each of X, Y, Z, and at N = 60 for (a,b,c) = (8,8,1).
  - Support 23: UNSAT at N = 36 for three matrices.
  - With p alone the search is SAT every time.
- **Non-vacuity of the word-level check** (`val_wl_sub.py`):
  - X file at D₀, N = 36: p plus one conditional word is SAT for 10 of the 12 conditional words and UNSAT for the two pinned-colour ones.
  - Route-A file at N = 60: p plus either single conditional word is SAT (p then avoids that pinned colour on its own block); both together are UNSAT.
  - So the contradiction comes from the pair of pinned colours.
- With level 1 = T°(2,1) and no hypothesis, support 8 is FEASIBLE (c = 0.556, a = b = 0.111), so the choice of level 1 matters.
- The word-level UNSAT answers arrive in under a second. I checked they are not an encoder artefact through the SAT sub-instances above, but I did not derive the contradiction by hand.

### 3.4 Other supports with two pinned colours (consistency check, not new results)

T° with the regions H(d,c₂), script `small_cover.py`, every file verified by both verifiers:
- Sample supports 16, 22 and 5 (the 3-leaf star with centre): all orbits certified. L-QD had already certified these with other depth-2 designs.
- Sample support 21: three of four orbits certified. Orbit {0,3} is FEASIBLE in both orientations (a heavy 3-cycle: D(0,2) = D(1,0) = 0.714, D(2,1) = 0.857). L-QD closed 21 with another design.

## 4. Support 55: why it is not closed

Support 55 is the diagonal plus the tree 2–1, 1–0, 0–3, 0–4 (both directions); only colour 5 is pinned. Write a = D(0,1), e = D(1,2), b = D(0,3), c = D(0,4). D is given in fractions of λ.

There are seven orbits of pairs of active colours. Four regions are empty (certified by empty-clause cuts, and shown by hand in TPROOF 9.3), so those certificates exclude nothing. The other three regions carry all of D-space and are open:

| Region | Design | Answer | Feasible D |
|---|---|---|---|
| {1,2}: b, c ≥ a + e | T(2,1), 14 nodes | FEASIBLE (37 s) | |
| | T(2,1) grown to 83 nodes | UNKNOWN at 700 s | last: a = 0.309, e = 0.025, b = c = 0.333, D(0,0) = 0.025 |
| | T(1,2), grown to 100 nodes | UNKNOWN at 700 s | last: a = 0.267, e = 0.067, b = c = 0.333 |
| | two level-1 words, 27 nodes | FEASIBLE (126 s) | a = 0.2857, e = 0.00095, b = 0.2867, c = 0.4267, D(0,0) = 0.00095 |
| {2,3} ~ {2,4}: e ≤ c, b ≤ c, b ≤ a + e | T(3,2), 14 nodes | UNKNOWN at 700 s and at 1500 s (5851 cuts) | none found, no proof |
| {3,4}: b, c ≤ e | T(4,3), grown to 87 nodes | FEASIBLE (38 s), then UNKNOWN at 900 s | a = 0.184, e = 0.632, b = 0.632, c = 0.046 |
| | two level-1 words, 27 nodes | FEASIBLE (78 s) | a = 0.174, e = 0.565, b = 0.043, c = 0.565 |

My reading, which is not a proof:
- In region {1,2} the feasible points run into the corner D(0,0) → 0, D(1,2) → 0, where the support degenerates to a 3-leaf star without centre.
- In region {3,4} they sit at two heavy transposition pairs.
- Support 55 has one pinned colour, so the two-pinned-colour mechanism that closes 8 and 23 is not available.
- Region {2,3} was never decided either way; a longer run of the 14-node instance is the cheapest next step.

## 5. Task 1 (defect classes) and task 3 (linear thresholds)

**Task 1 (Evidence).** Measured only for design `one`, at the recorded failing point of support 8 (a = b = 0.003λ, c = 0.294λ), grid 1/32, in `defect_links.jsonl`.
- 504 links were measured: 6 source cells × 4 covering colours × up to 24 target classes. The targets were single heavy cells, both heavy cells, single defect cells, unions of defect cells, the u = 0, v = 0 and u = 1 row classes, and the six agreement classes.
- 484 links are "full": a covering word may differ from the target colour on the whole target class (e = 1).
- The 20 links below 1 all cover in a pinned colour: heavy cell covered in colour 4 or 5 gives 0.19 into the other pinned class and 0.28 into A₂ or A₃; defect cell covered in colour 4 or 5 gives 0.69 into the other pinned class.
- Every link into a defect class or a heavy cell is full, so no triangle through such a class sums below 1.
- Not done: design `sub` for these links, the failing points of 23 and 55, and regions "defect mass ≤ ελ". Supports 8 and 23 no longer need it.

**Task 3 (implemented, Proved in TPROOF section 7, one Certified demonstration).**
- A link may carry a threshold L_i(D) that is an integer linear form in D. The verifier `tqbundle.check_linear` checks positivity, the lower bound on the target class and the weight sum exactly, in rational arithmetic, at every vertex of the region polytope (`polyv.py`).
- Demonstration: bundle `S4c_linear_n00_30` (md5 0896a1b9da3947cdb93181f3d95964ac), star with centre, n ≤ 0.30λ, thresholds (100, 84, 100)/100 · n: Certified.
- Negative control: the same data with n ≤ 0.33λ is rejected by the vertex check of the sum condition.
- With forms proportional to n there is no gain over constant weights. Forms with different coefficients on different cells were not searched.

## 6. Task 4: the 4-leaf star with centre for n > 0.65λ

Notation: n₁ ≤ n₂ ≤ n₃ ≤ n₄ are the leaf masses (sorted by renaming) and n = λ − D(0,0).

**Depth-2 design T(2,1)** (p covers a row of the second-smallest leaf's agreement class in the colour of the smallest leaf). After sorting, its region is all of D-space.
- It is FEASIBLE in every slice: n ≤ 0.35, 0.35–0.50, 0.50–0.65, 0.65–0.75, 0.75–0.85, ≥ 0.85, each in 16 to 42 s. Example at 0.65–0.75: D(0,0) = 0.25, leaves (0.027, 0.241, 0.241, 0.241).
- Grown to 92 nodes it is UNKNOWN at 900 s.
- It does not even exclude the slices n ≤ 0.65λ that the triangle certificates exclude. On the star, only the triangle rule has excluded anything.

**The design you asked for: requirement words on the centre rows.** Five level-1 words, one for each colour c = 1..5, each covering a (0,0)-row in colour c; conditional words below them grown from the LP solution.

| Region | Nodes | Answer | Feasible D: D(0,0); leaves |
|---|---|---|---|
| n ≥ 0.65λ | 6, 36, 66 | FEASIBLE | 0.2; (0.2, 0.2, 0.2, 0.2) |
| | 96 | FEASIBLE | 0.35; (0.15, 0.15, 0.175, 0.175) |
| | 126 | FEASIBLE | 0.125; (0.0625, 0.125, 0.125, 0.5625) |
| | 156 | FEASIBLE (stopped after six rounds, 149 s) | 0.273; (0.182 ×4) |
| n ≥ 0.95λ | 6 | FEASIBLE | 0.05; (0.2375 ×4) |
| | 46 | FEASIBLE | 0.038; (0.038, 0.038, 0.038, 0.846) |
| | 86 | FEASIBLE | 0.05; (0.125, 0.159, 0.287, 0.379) |
| | 126 | UNKNOWN at 700 s (17100 cuts) | |

With one centre-row word and 12 hand conditional words on n ≥ 0.95λ, the answer is FEASIBLE for colour 1, 4 and 5 (6 s, 29 s, 14 s). The feasible points have D(0,0) at the allowed maximum 0.05 and one or two heavy leaves, for example (0.062, 0.062, 0.062, 0.765).

So the engine does not exclude any part of 0.65λ < n ≤ λ with these designs. The 126-node instance near n = λ is undecided, not feasible.

**Transfer test (Evidence; agrees with L-ST).** Tree of L-QD's S4 certificate on the star with centre, with its hypotheses plus D(0,0) ≤ θλ:

| θ | Verdict | Seconds | Feasible D: D(0,0); leaves |
|---|---|---|---|
| 1/1000 | FEASIBLE | 15 | 0.001; (0.2136, 0.3582, 0.2136, 0.2136) |
| 1/200 | FEASIBLE | 101 | 0.005; (0.24, 0.24, 0.275, 0.24) |
| 1/50 | FEASIBLE | 53 | 0.02; (0.2044, 0.2044, 0.2044, 0.3667) |

- At θ = 1/1000 and 1/50 the mass p covers on the (5,5)-rows equals D(0,0), and p equals u or v on every row except a mass 2·D(0,0). At θ = 1/200 the solution found is different.
- All six conditional words are triggered in each solution.
- Word level, D(0,0) = one row: SAT for leaves (3,3,3,3), λ = 13, N = 78, so θ = 1/13 is realised below λ = 26. The decoded words pass my own brute-force check with all seven nodes active (`transfer_bf.py`): balance, D, requirements, no rainbow hexagon inside any node, agreement rule.
- UNSAT for leaves (2,2,2,2) with one centre row (λ = 9), and UNSAT without centre (λ = 8), as the S4 certificate requires.
- Extra probe at θ = 1/1000: requiring covered mass ≥ m·D(0,0) is FEASIBLE for m = 1 and UNKNOWN at 120 s for m = 2 and m = 10.

**REF_29's words (n = 0.96λ).** No certificate of this round excludes a region containing that D. The only new star certificate, `S4c_diag_10.json` (md5 addd10e0d54d40e5e651efc529fca212), is for an empty region, and the linear-threshold bundle covers n ≤ 0.30λ only.

## 7. Things to flag

- **Verifier files changed in round 2**, as REF_31 noticed:
  - `tqverify.py` now reads gzip files, and returns without a SAT call when a verified cut has an empty clause.
  - `tqbundle.py` gained `check_linear`.
  - `tqcover.py` accepts gzip and empty-clause certificates.
  - Current md5: `tqverify.py` 309af79d…, `tqbundle.py` 539f405a…, `tqcover.py` 89ba1cbf…, `dq.py` 4fa48a0b… (unchanged), `TPROOF.md` ce496caa….
- **What no program checks:** that the regions cover D-space. These are the hand arguments in TPROOF 9.1 and 9.2. Route A for support 8 needs none.
- **Stopped runs:**
  - I stopped the first support-55 batch after its fifth undecided run, to free the machine for verification.
  - I stopped and later resumed the T° batch to run your transfer test first.
  - Several of my "wait" shells were killed by the harness at their time limit; no computation was lost.
  - One early word-level check line had a matrix with the wrong support and was replaced.
- **Remark in TPROOF 9.6** on why (d,c₂) = (3,2) works for support 8 (the level-1 cell, an off-diagonal cell and the pinned pair partition the six colours) is a heuristic, not used in any proof.
- **Not done:**
  - defect links for design `sub` and for supports 23 and 55;
  - a search for non-proportional linear thresholds;
  - cover files and `tqcover.py` runs for the T° sets (each file is verified twice, but hypothesis-equals-region bookkeeping was run only for the 14-node covers);
  - any attempt on the other open sample supports (0, 27, 28, 30, 31, 34, 36, 38–42, 57, 135, 189, 193); all except 57 have no pinned colour, so T° does not apply to them;
  - a hand proof of the support-8 contradiction.

## 8. Files (all under `lanes/LQT/`)

- **Proofs:** `TPROOF.md` section 7 (linear thresholds), section 8 (regions by the two largest active diagonal cells, Proposition 8.2), section 9 (supports 8, 23, 55, star, T°, transfer test).
- **Certificates:** `certs/` (110 files, 76 MB, largest 7.3 MB, none gzipped).
- **Cover files:** `s8_all.cover.json`, `s23_diag.cover.json`, `s55_diag.cover.json` (the last is complete only for the four empty regions).
- **Verification records:** `results_qt.jsonl` (my verifier), `rverify_qt.jsonl` and `rverify_small.jsonl` (L-QR's verifier).
- **Run records:** `diag_cover.jsonl`, `small.jsonl`, `small_cover.jsonl`, `two_l1.jsonl`, `s4c_diag_map.jsonl`, `s4c_centre.jsonl`, `transfer.jsonl`, `defect_links.jsonl`, `val_wl.jsonl`.
- **Scripts:**
  - engine side: `grow.py`, `diag_cover.py`, `small.py`, `small_cover.py`, `two_l1.py`, `s4c_diag_map.py`, `s4c_centre.py`, `s4c_centre_hand.py`, `transfer_s4c.py`, `transfer_diag.py`, `transfer_bf.py`, `polyv.py`, `s4c_linear.py`, `defect_links.py`;
  - controls: `val_s8words.py`, `val_wl.py`, `val_wl_loo.py`, `val_wl_sub.py`, `cutsem_lp.py`.
