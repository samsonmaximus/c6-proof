# L-QT: the triangle rule inside the measure-coupled engine. 28 Nov 2026

## Lead notes (28 Nov, 05:05 UTC)
- **Status of everything below: certified by the lane, unrefereed** (referee REF_31 launched). The soundness document is `TPROOF.md`.
- **Outcome:** no named open support is closed. The rule excludes regions:
  - 4-leaf star with centre: n ≤ 0.65λ (eight bundles, leaves sorted by renaming). Open: n > 0.65λ. The lead's hand lemma NP4 (ref1) covers n < 0.162λ of this.
  - near regions (off-diagonal mass ≤ θλ) of sample supports 8, 23, 55 (θ = 0.55, 0.65, 0.55), J3+J3+(0,3),(3,0) (θ = 0.50), and capped supports 27, 34, 30 (θ = 1.20, 1.15, 1.05).
- **Lead check:** `tqbundle.py` re-run by the lead on `S4c_one_n00_30`, `S4c_sub_n50_60`, `near_s8_d55`: TRIANGLE CERTIFIED each time, bundle md5 and CNF headers equal to the report. This re-runs the lane's verifier; it is not an independent check.
- **Error in the lead's brief, found by the lane:** the brief named "weights with sum < 1" as the unsound case. It is the reverse: sum ≤ 1 with positive weights is valid, sum > 1 is not.
- **What the failures have in common (lead's reading of §4.2, §4.3 and of L-QR's interim message):** at every point where the rule stops, almost all disagreement of (u, v) sits on one transposition pair of cells and the remaining cells carry about 0.003λ each. There (u, v) is a split-compatible pair plus a few defect rows. Triangles on agreement classes cannot see the defect rows. Untested: triangles whose classes are the defect cells, at those points.
- **Limitation stated by the lane:** with constant weights a region is excluded only if the three worst cases, taken at different matrices, sum to at most 1. Thresholds linear in D would remove most of that loss; the verifier does not support them yet.

---

## Lane report (verbatim hand-back; the lane could not write this file itself)

# L-QT report: the triangle rule inside the measure-coupled engine. 28 Nov 2026. Unrefereed. Nothing committed.

**Delivery note.** The harness refused to let me write `lanes/LQT/REPORT.md` (sub-agents may not write report files), so this message is the only copy of the report; please save it. Everything else is in `/home/user/erdos811-workspace/prover/lanes/LQT/`: soundness in `TPROOF.md`, records in `results_qt.jsonl`, certificates in `certs/`.

## Headline
- **No named open support is closed.** The triangle rule is now in the engine with an independent verifier and a soundness proof, and it excludes stated regions of D-space for every target.
- **4-leaf star with centre: Certified for n ≤ 0.65 λ** (n = total leaf mass, so centre mass D(0,0) ≥ 0.35 λ), by eight triangle certificates. It is **not excluded for n > 0.65 λ** and stays Open. The rule cannot reach n = λ: at n = 0.96 λ the best triangle sums to about 1.4.
- **Near regions, Certified, one certificate each, no renaming** (θλ = largest allowed number of rows where u ≠ v):
  - sample supports 8, 23, 55: θ = 0.55, 0.65, 0.55;
  - J3+J3+(0,3),(3,0): θ = 0.50;
  - capped sample supports 27, 34, 30 (shape {4,2}): θ = 1.20, 1.15, 1.05.
- **New evidence for supports 27 and J3+J3+(0,3),(3,0):** the rule also kills at matrices far from the near region (the central matrix, and 9 of 10 resp. 5 of 5 random matrices). A full cover by more regions may exist; I did not build it.
- **Errors found:**
  - one false justification in NOTE3 (the convexity sentence; found independently, later confirmed by REF_30);
  - the task statement's "wrong weights (sum < 1)" has the inequality the wrong way round;
  - one bug of mine (weight order in `near_tri.py`), caught by a FEASIBLE answer, with no effect on any certificate.

## Terms
- λ = N/6. D = D_uv for the minimum-agreement non-sc pair (u, v). A **cell** is a colour pair (a, b) with D(a, b) > 0; its **class** is the set of rows with u = a, v = b. A_g is the agreement class of colour g.
- A **link** "(A_g, c) → A_h" is the one-word instance: a word w of the family has colour c on some row of A_g, and w differs from h on at least a fraction α of the rows of A_h. Its value **e** at a matrix D, or on a region, is the largest α for which the engine finds the instance feasible. A link is **dead** if the instance is infeasible even without the condition on A_h.
- A **triangle** is an ordering (g₁,c₁,g₂,c₂,g₃,c₃) of the six colours; here its classes are always A_{g₁}, A_{g₂}, A_{g₃}. Its links are (A_{g₁}, c₁) → A_{g₃}, (A_{g₃}, c₃) → A_{g₂}, (A_{g₂}, c₂) → A_{g₁}. It excludes D when three positive weights with sum ≤ 1 make all three links infeasible, that is when e₁ + e₂ + e₃ < 1.
- Designs of a link: **one** = the node (u, v, w) alone. **sub** = in addition the conditional words below w of the star designs: for every other agreement colour g′ and every colour c₃ outside {g′, g, c}, if a row with u = v = w = g′ exists, a word covering one such row in colour c₃.
- **Certified** = `tqbundle.py` reports `TRIANGLE CERTIFIED`: for each of the three instances every cut and every automorphism image is re-derived from integer multipliers (including those of the new rows), CaDiCaL says `s UNSATISFIABLE`, drat-trim says `s VERIFIED`, clause count = header, md5 recorded. The soundness proof is `TPROOF.md`, unrefereed.

## 1. The mathematics: what was checked and found
1. **Lemma T (NOTE2):** re-derived (`TPROOF.md` Lemma 1.1). The hypotheses force three distinct rows and three distinct words. `chk_note3.py` checks all 720 colour orders at type level and 300 random configurations; a hexagon in each. No error.
2. **Triangle rule and its "every word" consequence:** re-derived (Lemma 1.2, Corollary 1.3).
   - Classes may overlap or coincide; nothing changes.
   - c_i may be the colour u or v shows on T_i; u (or v) is then one of the covering words, and the instance must admit w = u and w = v. It does: `val_wu.py` finds 24 + 24 instances that w = u, resp. w = v, satisfies FEASIBLE, and 8 impossible controls INFEASIBLE.
   - **Weights must be positive with sum ≤ 1.** The task statement names "sum < 1" as the wrong case; it is the reverse. Sum < 1 is valid and weaker. Sum > 1 is not justified by the proof and is false for some vectors on covering split families: (0.51, 0.51, 0.51) fails in 184 of 18,000 trials, (0.7, 0.7, 0.7) in 589, (1, 1, 1) in 4,114.
   - For vectors with sum between 1 and 1.5 I found no counterexample in split families, and there is no proof. The verifier rejects every sum > 1 and, after REF_30, every zero weight.
3. **NOTE3 §1–§2 (Lemma NP4),** line by line and by computation (`chk_note3.py`, `chk_note3.out`):
   - Step 2: my own LP over the 400 combinations gives exactly the 12 stated ones, also for δ ≤ θλ with θ up to 2, so 2n < k is not needed for the star. Identity (E) and the flip/flip equivalence had 0 violations in 2,000 random matrices.
   - Steps 3 and 4 (allowed sets, the explicit hexagon in all 12 cases, forced values): confirmed.
   - Step 5: the three words have the stated types and the count is right.
   - **Error, justification only:** "n_a + n_b ≤ n/2 and n_b ≤ n/3; the function is convex, so it is at most 2/(k − n/4)" does not follow. On the region given by those two constraints the maximum is at (n/6, n/3) and is larger (0.986793 against 0.986667 at t = 0.16). The true region is 0 ≤ n_a ≤ n_b ≤ (n − n_a)/3, where the maximum is at (n/4, n/4). The bound and the threshold t < 0.1621 are correct.
4. **REF_30's three points** (received during the run):
   - Positive weights: enforced by `tqbundle.py`; every bundle of record has positive weights.
   - The instance carries the covering condition (the requirement "w = c_i on a row of the cell") and admits w = u and w = v. A region is excluded only if all three instances are infeasible with D free under the region's hypotheses.
   - Overlapping classes are allowed in `TPROOF.md`; all certificates here use three different agreement classes.

## 2. Engine extension
- **`dq.py`** (copy of L-QD's engine with L-QR's one-line patch): an instance may carry rows Σ a(τ) μ_n(τ) − Σ b(s) D(s) ≥ 0 on a node n. They enter the primal LP, the Farkas LP (multiplier θ ≥ 0, term θ·a in g_n and −θ·b in g_0), the exact integer re-evaluation of cuts, the automorphism test and the export.
- **`TPROOF.md`:** §1 Lemma T, the averaged inequality and the threshold form; §2 the extended cut rule with proof, and what UNSAT proves when such rows are hypotheses; §3 triangle certificates, Theorem 3.1 and region covers (using Lemma 2.1 of `LQR/RPROOF_head.md`); §5 what the verifiers check; §6 designs, exact regions and statements.
- **`tqverify.py`** (copy of L-QD's independent verifier): asserts θ ≥ 0, adds θ·a to g_n and subtracts θ·b from g_0 before the test g_0 ≤ 0, counts the row's node as used, checks that automorphisms permute the rows, and verifies every image from its integers.
- **`tqbundle.py`:** recomputes each row from the bundle data (classes, colours, weights) and compares it with the row in the instance. It also checks colours, positive weights, sum ≤ 1, equal support and hypotheses, and that node 1 is the unconditional coverage node of the link; then it runs `tqverify` on each instance.
- **`tqcover.py`:** bookkeeping of a cover only. That the regions contain the claimed part of D-space is a hand argument (`TPROOF.md` Proposition 6.1).
- **A limitation found on the way.** With constant weights a region is excluded only if the worst cases of the three links, taken separately over the region, sum to ≤ 1, and the three worst cases sit at different matrices. Thresholds linear in D would remove most of this loss. The engine rows allow them; the bundle format and verifier do not.

## 3. Validation and negative controls
| control | outcome |
|---|---|
| (a) NOTE3 Step 5, n ≤ 0.16 λ, weights (0.340, 0.324, 0.336), design one | All three instances INFEASIBLE in 0.1 s; bundle `np4_16_100` Certified. The engine lacks no fact: with n ≤ 0.30 λ and weights 1/3 it is still infeasible. |
| (b) averaged inequality on real families (`val_sem.py`) | Covering split families, N = 12, 18, 24: 80,640 evaluations (cells, unions of two cells, random row sets; 240 colour orders; words chosen adversarially), no violation, smallest sum exactly 1. L-QB's 100 saved families (none is covering): 104,650 evaluations where the three classes are covered, no violation, smallest sum 1. |
| (c) realisable instances stay feasible (`val_real.py`; L-QD's words for sample supports 8, 5, 16) | 36 trials with one word (D fixed and D free) and 12 with all 56–64 words: FEASIBLE every time, 0 cut clauses false on the words. No cut in these runs used the new row, so this alone tests little. |
| (c′) REF_29's words (N = 156, S4 design (5,1), n = 25λ/26) (`val_ref29.py`) | The point lies in none of the eight certified regions. The instance of the file is FEASIBLE at the true D and stays FEASIBLE with true rows added. 2,591 cut clauses evaluated on the words, 112 using the new row, 0 false. |
| (c″) LP test of cut clauses, independent of the multipliers (`cutsem_lp.py`) | 8 instance certificates, 800 clauses, 588 using the new row: all valid. Without the row 409 of the 588 become invalid; with one literal released 282 of 584 become invalid. |
| (d) wrong weights, verifier side (`val_wrong_s4c.py`) | Star, 0.40 ≤ n/λ ≤ 0.45: the minimal infeasible weights are (0.45, 0.39, 0.45), sum 1.29, so no valid vector kills there with this triangle and design. With exactly these weights all three instances are INFEASIBLE and each passes CaDiCaL and drat-trim as a statement about one word; `tqbundle` rejects the bundle. |
| (d) wrong weights, semantic side | On real covering families the rule's conclusion fails for (0.51,0.51,0.51), (0.7,0.7,0.7), (1,1,1). For (0.45, 0.39, 0.45) itself no counterexample was found in 37,920 trials. That kill is flagged by the weight check, not by a real family. |
| (d) engine on a real family (`val_wrong.py`) | Full split family at N = 12, 12 triangles: with valid weights the realised instance is FEASIBLE every time. With wrong weights the engine "killed" the real pair in 0 of 12, so I have no example of an unsound engine kill of a real pair. |
| verifier tampering (`val_verifier.py`) | Genuine bundle accepted. Rejected: weights of sum 1.6; bundle weights that differ from the rows in the instances; θ set to 0 in the cuts; the row weakened in the file with cuts kept; colours not the six colours; a class outside S; a zero weight. |

## 4. Targets
Supports are six rows of the 6 × 6 pattern (row = colour of u, column = colour of v).

### 4.1 4-leaf star with centre `11111./11..../1.1.../1..1../1...1./.....1`
n_l = D(0,l) = D(l,0), n = Σ n_l, centre D(0,0) = λ − n. Every permutation of the leaves {1,2,3,4} stabilises S, so by Lemma 2.1 of RPROOF the leaves may be renamed so that n₁ ≤ n₂ ≤ n₃ ≤ n₄; n is unchanged.

**Certified: no minimum-agreement non-sc pair has this support with n ≤ 0.65 λ** (`certs/S4c_n_le_65.cover.json`; `tqcover`: ALL REGIONS CERTIFIED).

| region (always n₁ ≤ n₂ ≤ n₃ ≤ n₄) | colours | weights | designs of links 1, 2, 3 |
|---|---|---|---|
| n ≤ 0.30 λ | (1,0,5,4,2,3) | (70,60,70)/200 | one, one, one |
| 0.30 ≤ n/λ ≤ 0.33 | same | (71,59,70)/200 | one, one, one |
| 0.33 ≤ n/λ ≤ 0.34 | same | (71,59,70)/200 | one, one, one |
| 0.34 ≤ n/λ ≤ 0.35 | same | (71,59,70)/200 | one, one, one |
| 0.35 ≤ n/λ ≤ 0.50 | (4,0,5,1,2,3) | (11,5,4)/20 | one, sub, sub |
| 0.50 ≤ n/λ ≤ 0.60 | same | (13,4,3)/20 | one, sub, sub |
| 0.60 ≤ n/λ ≤ 0.65 and 2n₁ ≥ n₄ | same | (26,9,5)/40 | one, sub, sub |
| 0.60 ≤ n/λ ≤ 0.65 and n₄ ≥ 2n₁ | same | (28,7,5)/40 | one, sub, sub |

- With colours (4,0,5,1,2,3) the links are (A₄, 0) → A₂, (A₂, 3) → A₅ and (A₅, 1) → A₄. The first is weak: its worst case on a shell n ≤ hi·λ is about hi. The other two are strong with design sub.
- The neutral class A₅ must be covered in the colour of the smallest leaf. With the largest leaf's colour the same link is feasible at weight 0.25 already at n = 0.45 λ.
- Design one alone stops at 0.35 λ on shells. Pointwise it kills at the four matrices tried with n = 0.40 λ and at none with n ≥ 0.42 λ.
- **Uncovered region: n > 0.65 λ.** The attempt on 0.65 ≤ n/λ ≤ 0.70 failed on the link (A₅, 1) → A₄:
  - feasible at the symmetric matrix n_l = 0.175 λ with weight 0.20 (balanced half);
  - feasible at n = (0.128, 0.133, 0.184, 0.255) λ with weight 0.125 (skewed half);
  - meanwhile (A₄, 0) → A₂ alone needs 0.69, resp. 0.77, on those halves.
- No certificate of the existing kind (S4 design alone) was produced.

### 4.2 Sample supports 8, 23, 55 (feasible under design L1)
Region: the off-diagonal cells of D sum to at most θλ. No renaming is used; design one.

| support | θ certified | colours | weights | first θ that fails, with a feasible point |
|---|---|---|---|---|
| 8 `11.1../111.../.11.../1..1../....1./.....1` | 0.55 | (0,1,2,3,4,5) | (72,97,71)/240 | 0.60: D(0,1) = D(1,0) = 0.294 λ, all other off-diagonal cells 0.003 λ |
| 23 `1111../111.../1.1.../1..1../....1./.....1` | 0.65 | (0,1,3,2,4,5) | (81,118,41)/240 | 0.70: D(0,1) = 0.308 λ, D(1,0) = 0.292 λ, others ≤ 0.033 λ |
| 55 `11.11./111.../.11.../1..1../1...1./.....1` | 0.55 | (0,1,2,3,5,4) | (72,97,71)/240 | 0.60: D(0,1) = D(1,0) = 0.291 λ, others 0.003 λ |

Not excluded beyond θ. At the failing θ all three links are feasible at valid weights, each at a matrix that puts almost all disagreement on one transposition pair of cells, where (u, v) is nearly split-compatible. All points are in `near_fail.jsonl`.

### 4.3 J3+J3+(0,3),(3,0) and three capped supports of shape {4,2}
| support | θ certified | colours | weights | first θ that fails, with a feasible point |
|---|---|---|---|---|
| J3+J3+(0,3),(3,0) `1111../111.../111.../1..111/...111/...111` | 0.50 | (0,1,2,3,4,5) | (80,80,80)/240 | 0.55: D(4,5) = D(5,4) = 0.251 λ, others 0.004 λ |
| 27 `1.11../.111../.11.../1..1../....11/....11` | 1.20 | (0,3,1,2,4,5) | (72,96,72)/240 | 1.25: D(0,3) = 0.609 λ, D(3,0) = 0.613 λ, others ≤ 0.008 λ |
| 34 `1111../1111../1111../1..1../....11/....11` | 1.15 | (1,2,4,5,3,0) | (99,71,70)/240 | 1.20: D(4,5) = D(5,4) = 0.591 λ, others ≤ 0.004 λ |
| 30 `11...1/11..1./..11../..11../.1..1./1....1` | 1.05 | (2,3,4,1,5,0) | (66,87,87)/240 | 1.10: D(0,1) = D(1,0) = 0.544 λ, others 0.002 λ |

All seven near-region bundles are Certified. Beyond the near region there is Evidence only:
- **Support 27, central matrix** (3.4 λ disagreement rows): every link with source A₄ or A₅, and every link covering A₀…A₃ in colour 4 or 5, is dead; 144 of 240 triangles kill.
- **J3+J3+(0,3),(3,0), central matrix** (4.0 λ disagreement rows): 32 triangles kill, the best with e = (0.56, 0, 0).
- **Support 27, whole far region δ ≥ 1.2 λ with D free:** no single triangle kills (`far_tri.py`). A cover of the middle needs several regions; D-space has dimension 4. Not built.

### 4.4 Pure 5-leaf star, no ordering hypothesis
At the symmetric matrix every link has e = 0.906 with design one, so all 120 triangles sum to 2.72. With design sub the links (A_l, 0) → A_l′ keep e = 0.875 and the links (A_l, l′) → A_l″ are dead, which is Theorem S5 at a point where its ordering hypothesis holds. The rule adds nothing here. No free-D run was made.

## 5. Power table
Evidence only. D is fixed; e is on a grid; "kills" counts triangles whose three smallest infeasible grid weights sum to ≤ 1.

**4-leaf star with centre, design one, 240 triangles on agreement classes (grid 1/64).**

| n/λ | leaves n_l/λ | kills | smallest sum | median | largest |
|---|---|---|---|---|---|
| 0.40 | 0.10 each | 24 | 0.953 | 1.63 | 1.98 |
| 0.40 | 0.05, 0.05, 0.15, 0.15 | 12 | 0.891 | 1.66 | 2.06 |
| 0.40 | 0.02, 0.02, 0.18, 0.18 | 4 | 0.859 | 1.67 | 2.11 |
| 0.40 | 0.01, 0.13, 0.13, 0.13 | 12 | 0.938 | 1.63 | 2.03 |
| 0.42 | 0.105 each | 0 | 1.000 | 1.66 | 2.06 |
| 0.44 | 0.11 each | 0 | 1.047 | 1.69 | 2.14 |
| 0.45 | 0.02, 0.02, 0.02, 0.39 | 0 | 1.141 | 1.84 | 2.52 |
| 0.45 | 0.02, 0.02, 0.20, 0.21 | 0 | 0.984 | 1.78 | 2.34 |
| 0.45 | 0.03, 0.14, 0.14, 0.14 | 0 | 1.047 | 1.72 | 2.23 |
| 0.50 | 0.05, 0.10, 0.15, 0.20 | 0 | 1.125 | 1.84 | 2.50 |
| 0.50 | 0.125 each | 0 | 1.203 | 1.83 | 2.41 |
| 0.72 | 0.18 each | 0 | 1.844 | 2.31 | 2.66 |
| 0.96 | 0.24 each | 0 | 2.594 | 2.88 | 2.94 |

With arbitrary cells as classes (9,072 triangles) at n = 0.50 λ symmetric: no kill, smallest sum 1.156, attained by agreement classes, median 3.0. Off-diagonal classes do not help.

**Same support, design sub (grid 1/16), triangle (1,0,5,2,3,4): links (A₁,0) → A₃, (A₃,4) → A₅, (A₅,2) → A₁.**

| n/λ | leaves | e of the three links | sum |
|---|---|---|---|
| 0.45 | 0.02, 0.02, 0.02, 0.39 | 0.31, 0.19, dead | 0.50 |
| 0.50 | 0.125 each | 0.375, 0.0625, 0.125 | 0.56 |
| 0.72 | 0.18 each | 0.625, 0.0625, 0.1875 | 0.875 (grid weights sum to 1.06) |
| 0.96 | 0.24 each | 0.9375, 0.125, 0.3125 | 1.375 |

At n = 0.96 λ symmetric all 13 link types were measured with design sub:
- (A_l,l′) → A₅: 0.125;
- (A₅,l) → A_l′ and (A_l,5) → A_l′: 0.31;
- (A₀,l) → A₅ and (A_l,0) → A₅: 0.625;
- (A_l,l′) → A_l″: 0.81;
- (A_l,0) → A_l′, (A₅,0) → A_l, (A₀,l) → A_l′, (A₀,5) → A_l: 0.94;
- every link into A₀: 1.

The smallest triangle sum over all types is 1.375.

**Other supports, design one, triangles on agreement classes (grid 1/32).** "Central" = every perfect matching inside S once; "agree10/40" = the identity matching weighted 10 or 40 times all others together.

| support, D | disagreement rows / λ | kills of 240 | smallest sum | median | e of the best triangle |
|---|---|---|---|---|---|
| 8, central | 2.00 | 0 | 1.69 | 2.78 | 1.0, 0.69, 0 |
| 8, agree10 | 0.23 | 40 | 0.16 | 1.19 | 0.06, 0, 0.09 |
| 8, agree40 | 0.06 | 40 | 0.00 | 1.00 | 0, 0, 0 |
| 23, central | 1.80 | 0 | 1.88 | 2.69 | 0.78, 0.09, 1.0 |
| 23, agree10 | 0.21 | 36 | 0.16 | 1.16 | 0.06, 0, 0.09 |
| 23, agree40 | 0.06 | 36 | 0.00 | 1.00 | 0, 0, 0 |
| 55, central | 2.29 | 0 | 1.56 | 2.56 | 1.0, 0.56, 0 |
| 55, agree10 | 0.24 | 112 | 0.13 | 1.09 | 0.06, 0.06, 0 |
| 55, agree40 | 0.07 | 112 | 0.00 | 0.97 | 0, 0, 0 |
| J3+J3+(0,3),(3,0), central | 4.00 | 32 | 0.56 | 2.00 | 0.56, 0, 0 |
| J3+J3+(0,3),(3,0), agree10 | 0.37 | 240 | 0.03 | 0.19 | 0.03, 0, 0 |
| J3+J3+(0,3),(3,0), agree40 | 0.10 | 240 | 0.00 | 0.00 | 0, 0, 0 |
| 30, central | 3.00 | 0 | 1.38 | 2.19 | 0.16, 0.56, 0.66 |
| 30, agree10 | 0.30 | 240 | 0.06 | 0.16 | 0.03, 0, 0.03 |
| 30, agree40 | 0.08 | 240 | 0.00 | 0.00 | 0, 0, 0 |
| 27, central | 3.40 | 144 | 0.00 | 0.91 | 0, 0, 0 (dead links) |
| 27, agree10 | 0.34 | 240 | 0.00 | 0.06 | 0, 0, 0 |
| 27, agree40 | 0.09 | 240 | 0.00 | 0.00 | 0, 0, 0 |
| pure 5-leaf star, symmetric | 2.00 | 0 of 120 | 2.72 | 2.72 | 0.91, 0.91, 0.91 |

**Random matrices (random positive combinations of the perfect matchings inside S; grid 1/16).**
- Support 27, 10 matrices with 1.65 λ to 3.86 λ disagreement rows: 9 are killed by 96 to 184 triangles each, with smallest sum 0 (dead links). One (3.86 λ) is not killed; its smallest sum is 1.0.
- J3+J3+(0,3),(3,0), 5 matrices with 3.8 λ to 4.1 λ: all killed by 40 to 92 triangles, smallest sums 0.31 to 0.50.
- Support 8, 5 matrices with 0.92 λ to 2.18 λ: one killed (0.92 λ, smallest sum 0.69); the others have smallest sums 1.0 to 1.75.

Reading of the tables:
- The rule is strong when u and v agree on most rows. For supports 8, 23, 55 and the star it loses its grip as disagreement grows.
- For supports 27 and J3+J3+(0,3),(3,0) it bites at both ends; the gap is at matrices whose disagreement sits on one transposition pair of cells.
- The inequality itself has no slack (smallest sum exactly 1 on split families). All the power comes from how small the engine can prove the three e's to be.

## 6. Not done, limits, process
- **Not attempted:**
  - design sub or L1 on the near regions of the other supports;
  - a region cover of the middle of D-space for supports 27 and J3+J3+(0,3),(3,0);
  - certificates with thresholds linear in D;
  - triangles whose classes are unions of cells (the bundle format supports them);
  - the pure 5-leaf star with D free;
  - a search for existing-style certificates on the star. Several dead links at fixed D show where such certificates exist.
- The cover argument for the star ("after sorting the leaves, the eight regions contain every D with n ≤ 0.65 λ") is a three-line hand argument in `TPROOF.md`; `tqcover.py` checks only that each region's hypotheses are those of its bundle.
- Power tables and all e values are engine answers at fixed D on a grid. FEASIBLE answers are statements about the relaxation; none was realised as words.
- `TPROOF.md` is unrefereed. The trust base of a certificate is TPROOF and DPROOF, `tqverify.py`, `tqbundle.py`, Python integers and drat-trim. `tqbundle.py` imports `tqverify.py`; neither imports the engine.
- `results_qt.jsonl` also holds records of control runs (`b.bundle.json` is the genuine bundle copied by `val_verifier.py`). The last record of a bundle of record is the one of record.
- Process: one heavy process at a time, niced, with timeouts. A few times a short light run (under 4 minutes) overlapped a queued job.
- My bug, fixed: `near_tri.py` passed the weights to the bundle in link order (1, 3, 2) instead of (1, 2, 3). Three bundles failed to build because of it; none was produced wrongly, and `tqbundle` recomputes each row from the bundle, so a wrong order cannot be certified.

## 7. Certificates of record
All are `TRIANGLE CERTIFIED`; every instance is `s UNSATISFIABLE`, `s VERIFIED`, header = clause count.

| bundle | md5 of the bundle file | instance CNF headers (first 8 hex digits of CNF md5) |
|---|---|---|
| `S4c_one_n00_30` | 594ec6893b90996f29161a1ecebb6673 | p cnf 198 1113 (9d67d416); p cnf 198 1115 (816100f5); p cnf 198 1112 (e6782d13) |
| `S4c_one_n30_33` | 6792a06f36d2255680c78099faf56c9e | p cnf 198 1119 (dd3edacf); p cnf 198 1117 (9b5e4c7c); p cnf 198 1112 (e6782d13) |
| `S4c_one_n33_34` | 957cb7ce96a4be0b5bcc7330064aadf0 | p cnf 198 1119 (dd3edacf); p cnf 198 1117 (9b5e4c7c); p cnf 198 1112 (e6782d13) |
| `S4c_one_n34_35` | 2fcc596ce107d8f79fe78256805ce777 | p cnf 198 1116 (84fd289e); p cnf 198 1117 (de4f571c); p cnf 198 1112 (e6782d13) |
| `S4c_sub_n35_50` | 5a0beca460aafb53bf8ff9234bcfb088 | p cnf 198 1117 (8ed1f7cc); p cnf 5868 57131 (66da7ed9); p cnf 5979 58144 (ec2033cb) |
| `S4c_sub_n50_60` | 2ec024441f5e4c72c98b4ec38147a821 | p cnf 198 1119 (873093bf); p cnf 6657 62933 (02408d29); p cnf 6802 64381 (4c40a337) |
| `S4c_sub_n60_65_bal` | 70166360babfd07158c476fbe3a5cb63 | p cnf 198 1119 (87e735f3); p cnf 6742 63442 (02e541af); p cnf 7214 67700 (30d9eb0b) |
| `S4c_sub_n60_65_skew` | 5c636b4072158311769f21c2ea8d13f6 | p cnf 198 1119 (c2c16cb4); p cnf 6277 59830 (3c939f8c); p cnf 7154 65915 (3be8366d) |
| `near_s8_d55` | 1bd11aa9eef7490b5093f80015ad7b22 | p cnf 186 1051 (5f4ad3ab); p cnf 186 1043 (403ec009); p cnf 186 1037 (879da41a) |
| `near_s23_d65` | bcc06fb74246a03bbf55595041d0ab27 | p cnf 192 1076 (f278e2b0); p cnf 192 1076 (0a63a638); p cnf 192 1070 (2453071a) |
| `near_s55_d55` | 2a5eb2181b7fc438484f97e61e5c25b3 | p cnf 198 1111 (5016ecec); p cnf 198 1109 (5725ff84); p cnf 198 1110 (e22b0e69) |
| `near_J3J3_03_30_d50` | 9b0a51ef0b9cc05443a2a6c1511fafac | p cnf 234 1329 (155f7c23); p cnf 234 1329 (a86e5bf5); p cnf 234 1328 (da7f8808) |
| `near_s27_d120` | 53ec5dc5c191e8c7c2da6765b8661ebf | p cnf 198 1107 (cf37138c); p cnf 198 1107 (c6091bb0); p cnf 198 1106 (7e9bc21a) |
| `near_s34_d115` | b5e940048e6cdc6b204d56f372842d82 | p cnf 222 1260 (d6997330); p cnf 222 1253 (b72a8feb); p cnf 222 1258 (6c078ca9) |
| `near_s30_d105` | 45a57c0aeedc232dd4b966766260d10a | p cnf 198 1108 (542e1d78); p cnf 198 1107 (6ee0cd4d); p cnf 198 1107 (20a63130) |
| `np4_16_100` (validation (a)) | c3708b686d709e205b263527f4e6c9d7 | p cnf 198 1108 (5e506111); p cnf 198 1111 (be7e0d1a); p cnf 198 1109 (12979ba0) |

Instance CNFs of different shells can coincide (same clause set, different multipliers and hypotheses); the md5 of the instance certificate in `results_qt.jsonl` distinguishes them.

File md5 at hand-back: `TPROOF.md` 3e019a54…, `dq.py` 4fa48a0b…, `tqverify.py` 56dbee67…, `tqbundle.py` 35403ff3…, `tqcover.py` 219c4d71….

## 8. Files (`/home/user/erdos811-workspace/prover/lanes/LQT/`)
- **Soundness and records:** `TPROOF.md`, `results_qt.jsonl`, `certs/` (29 MB; bundles `*.bundle.json`, cover `S4c_n_le_65.cover.json`)
- **Engine and verifiers:** `dq.py`, `tri.py`, `mkbundle.py`, `tqverify.py`, `tqbundle.py`, `tqcover.py`, `mkcover.py`
- **Targets:** `s4c.py`, `s4c_cover.py`, `linkw.py`, `linkx.py`, `near_tri.py`, `near_fail.py`, `far_tri.py`, `s5_probe.py`
- **Power:** `power.py`, `power2.py`, `probe1.py`, `exact_e.py`, `dgen.py`, `run_power.sh`, `rand_power.sh`; data in `power.jsonl`, `power2.jsonl`, `power2_summary.jsonl`, `s4c_cover.jsonl`, `near_tri.jsonl`, `near_fail.jsonl`, `far_tri.jsonl`, `s5_probe.jsonl`
- **Checks and controls:** `chk_note3.py`, `val_sem.py`, `val_real.py`, `val_ref29.py`, `val_wu.py`, `val_wrong.py`, `val_wrong_s4c.py`, `val_wrong_find.py`, `val_verifier.py`, `cutsem_lp.py`, with their `.out` files (`val_wrong_vectors.out` holds the per-vector counts)
- **Scratch (logs, CNFs, superseded certificates):** `/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/`
