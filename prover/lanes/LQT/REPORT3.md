# L-QT round 3 report (saved by the lead)

## Lead notes (28 Nov 2026, 11:25 UTC)
- **Status: lane results, unrefereed; not checked by the lead.**
- **No counterexample.** Every decided whole-family instance on the 4-leaf star with centre is contradictory, by rainbow-freeness and balance alone (no rule of record), at N = 30 to 78.
- **Word-level theorems at explicit sizes:** on 10 tables with λ from 5 to 9, no covering rainbow-free family contains a pair with that table (32 demand sets, DRAT VERIFIED). These are finite results, one table at a time.
- **The capacity conjecture (TPROOF 10.5), centre size 1:** complete rows in A_5 ∪ A_g number at most n_g + (smallest other leaf). 30 of 30 decided points. A proof would close the star with centre 1 for every N without the engine. For centre size 2 and 3 no formula fits and the data are not monotone: a warning that the clean formula may be an artefact of small cases.
- **What is understood:** balance is the binding constraint; a role word of leaf colour a draws on the leaf rows of g and of a; one hexagon lemma is proved (10.3 to 10.4) and forces a role word of a complete row of one class off u's colour on the complete rows of the other class.
- **What is missing:** the unit of account for the count, hence the proof, hence the lift. The number of rows needed is unbounded, so no bounded design exists if the law holds.

---

# L-QT round-3 report (28 Nov 2026): word-level search on the 4-leaf star with centre

The star with centre is contradictory at word level on every small table tried, through rainbow-freeness and balance alone. The general statement that would close it for every N is a conjecture with evidence, not a proof. No satisfiable FULL instance was found, so there is no counterexample to (H)_N.

Proofs, the lemma and full tables are in `prover/lanes/LQT/TPROOF.md` section 10 (md5 d69c1658f0318684b181b8afadb3cc79). Nothing here is refereed. The same content was already sent to the lead as messages (three interims, a final report and one correction); this hand-back supersedes them.

## 1. What is established

- **FULL question, bounded m (Evidence only).** Covering with m further words is UNSAT, DRAT VERIFIED, at:
  - N = 78, table (1; 3,3,3,3), m = 6: variant F in 199 s, variant R in 153 s.
  - N = 30, table (1; 1,1,1,1): m = 5, 6, 7 in variant F; m = 5 to 8 in variant R. m = 8 in F is undecided at 300 s.
  - m = 5 is the least m for which covering is possible at all, and cost grows fast with m.
- **Word-level theorems at explicit N and table.** With one role word per demand (so any number of words) and variant F (no rule on pairs), 32 demand sets are unsatisfiable, each DRAT VERIFIED with clause count equal to header. They lie on 10 tables with λ from 5 to 9. For each such table this proves that no covering rainbow-free family of balanced words contains a pair with that table at that N (TPROOF Proposition 10.2).
- **Smallest instance.** N = 30, table (1; 1,1,1,1), six role words: colour 4 on the centre row; colours 1 and 2 on one row of A_5 and colour 4 on another; colours 2 and 3 on one row of A_1. CNF `p cnf 16056 457998`, md5 834c6d079dffe3f5e7b90a4bad2f1055, VERIFIED. This 6-set is satisfiable on other tables, so minimal sets are not stable across tables.
- **Matching form.** Re-derived (TPROOF Fact 10.1) and tested by brute force on 3000 random families (`pm_fact.py`): the direct definition and the matching form give the same bad row triples every time.
- **SAT answers.** All 43 were decoded and checked by two hexagon programs that do not use the CNF, plus balance, table and demands.

## 2. The law for the number of complete rows

A row is "complete" when every colour is demanded on it. The sets tested are: all centre rows complete, r5 complete rows of A_5, r1 complete rows of a leaf class A_g.

**Centre size 1.** On all 30 decided points (17 UNSAT, 13 SAT; λ = 5 to 13) the set is contradictory exactly when r5 + r1 > n_g + (smallest of the other three leaves). This is a fit, not a theorem.

| Table (c; n1..n4) | λ | Class, n_g | Min other leaf | Cap | SAT at (r5, r1) | UNSAT at (r5, r1) |
|---|---|---|---|---|---|---|
| 1; 1,1,1,1 | 5 | A_1, 1 | 1 | 2 | (1,1) | (2,1) (1,2) (2,2) (5,1) (1,4) |
| 1; 2,1,1,1 | 6 | A_1, 2 | 1 | 3 | (1,1) (2,1) (1,2) | (2,2) |
| 1; 2,1,1,1 | 6 | A_2, 1 | 1 | 2 | | (2,1) (1,2) |
| 1; 1,1,1,2 | 6 | A_1, 1 | 1 | 2 | (1,1) | (2,1) (2,2) |
| 1; 1,1,1,2 | 6 | A_4, 2 | 1 | 3 | (1,2) (2,1) | |
| 1; 1,2,2,2 | 8 | A_1, 1 | 2 | 3 | (2,1) (1,2) | (2,2) |
| 1; 1,2,2,2 | 8 | A_2, 2 | 1 | 3 | (1,2) (2,1) | (2,2) |
| 1; 1,2,2,3 | 9 | A_1, 1 | 2 | 3 | | (2,2) |
| 1; 1,1,1,5 | 9 | A_1, 1 | 1 | 2 | | (2,2) |
| 1; 2,2,2,2 | 9 | A_1, 2 | 2 | 4 | (2,2) | (3,2) (2,3) (3,3) |
| 1; 3,3,3,3 | 13 | A_1, 3 | 3 | 6 | (3,3) | |

Points against the alternatives:
- **r grows with λ:** at λ = 9, (2,2) is SAT for leaves (2,2,2,2) and UNSAT for leaves (1,2,2,3).
- **r is a fraction of |A_1|:** |A_1| = 7 gives (2,2) SAT (leaves 2,2,2,2), but |A_1| = 8 gives (2,2) UNSAT (leaves 1,2,2,3).
- **r is n_g + 1 for the class's own leaf:** (1; 2,1,1,1) with A_1 (n_g = 2) is UNSAT at (2,2), and (1; 1,2,2,2) with A_1 (n_g = 1) is SAT at (1,2).
- **The two classes pool:** (3,2) and (2,3) are both UNSAT at leaves (2,2,2,2), while (2,1) and (1,2) are both SAT at leaves (1,2,2,2).

**Centre size 2 and 3.** No formula fits, and the one-sided "+ (c − 1)" reading is not confirmed.

| Table | SAT at (r5, r1) | UNSAT at (r5, r1) |
|---|---|---|
| 2; 1,1,1,1 | (1,1) (2,1) (3,1) | (1,2) (2,2) |
| 2; 1,1,1,2 | | (1,2) (2,1) (3,1) |
| 2; 2,1,1,1 | (3,1) (4,1) | (1,3) (2,2) (3,2) |
| 2; 2,2,2,2 | (2,2) | |
| 3; 1,1,1,1 | (1,2) (2,1) (2,2) (3,1) (4,1) | |

These data are not monotone in the leaves: (2,1) is SAT at (2; 1,1,1,1) and UNSAT at (2; 1,1,1,2). That is a warning that the clean centre-1 formula may be an artefact of small cases.

**Other patterns at N = 30, table (1; 1,1,1,1):**
- Centre + one complete row in each of A_5, A_1, A_2: UNSAT.
- Centre + one complete row in each of A_1 to A_4: SAT.
- Centre + two rows of A_1 + one of A_2: UNSAT.
- Centre + all five rows of A_5: SAT. Centre + all four rows of A_1: SAT.
- Without the centre demands, (2,1) and (1,2) are SAT and (2,2) is UNSAT.
- Class-level demands ("some row of the class", the engine's kind) for centre + A_5 + A_1 are SAT; larger class-level sets were undecided at 120 s.

## 3. What the contradiction uses

- **Balance is the resource constraint.** With unbalanced role words, the set "centre + all rows of A_5 + all rows of A_1" (50 words) is SAT at N = 30, words checked. The rule of record is not used anywhere.
- **A single complete row already needs one unit.** "Neutral on leaf l" means: on the 2·n_l leaf rows the word takes only 0 or l, and l exactly n_l times. With every role word neutral on every leaf, a single complete row of A_5 or of A_1 is SAT; if the centre row must also stay at 0 it is UNSAT.
- **Which leaves a role word draws on**, tested by added constraints at the boundary points (1; 1,1,1,1) (1,1) and (1; 2,1,1,1) (2,1), (1,2):
  - Every role word neutral on every leaf except g and the leaf of its own colour: SAT.
  - Additionally, role words of one leaf colour a neutral on leaf g: UNSAT.
  - Role words of colour 0 or 5 neutral on leaf g: still SAT.
  - Neutral on any single leaf for all words: UNSAT.
  - So a role word of leaf colour a uses the leaf rows of g and of a, which matches a cap of n_g + n_a, binding for the smallest a.
- **Forced values (exact over all models, N = 30 boundary).** A role word of leaf colour a for the complete A_5 row takes only 0 or a at the complete A_1 row, and symmetrically; it never takes u's colour there. The stored boundary models at N = 54 and 78 agree on 15 of 16 and 35 of 36 such entries.
- **One lemma is proved** (TPROOF 10.3–10.4): if w covers a pinned row in leaf colour a and agrees with u at a row z of A_g, then every word covering z in a third leaf colour c has no cell {0, l} against u or v (l the fourth leaf).
- **How balance is restored in the models.** Complete rows of A_g are set to 0, with the zeros taken from leaf-g rows turned from 0 to g. Complete A_5 rows are set to the word's own colour a, with the displaced 5's on leaf-a rows.
- **Not found: the unit of account.** Three candidate counts were tested as added constraints and each fails on some boundary point: gain of colour l on leaf l; third colours on the own leaf; distance to the nearer pure pattern on leaves g and a.
- **Not done:** the injection test (two complete rows served only through one common leaf row).

## 4. The statement to prove (Open)

**Conjecture (TPROOF 10.5).** Let u, v be balanced with the star table of centre 1 and leaves n_1..n_4 ≥ 1, and Π ∋ u, v a rainbow-free family of balanced words, with no condition on agreements. If the centre row, r5 ≥ 1 rows of A_5 and r1 ≥ 1 rows of A_g are complete in Π, then r5 + r1 ≤ n_g + min over a ≠ g of n_a.

- **Hypotheses used:** rainbow-freeness and balance of every word. Not the rule of record, and not covering beyond the named rows.
- **Consequence:** in a covering family r5 + r1 = 2λ − n_g > λ > n_g + min n_a, so the conjecture closes the star with centre 1 for every N without the engine.
- **Evidence for:** 30 of 30 points.
- **Evidence against or limiting:**
  - Only λ ≤ 13 was reached, and at λ = 13 only one SAT point.
  - The centre-2 and centre-3 data follow no analogous formula and are not monotone.
  - The centre demands matter at the threshold.
- **Proved towards it:** only the hexagon lemma and its corollary. I attempted the smallest case, (1; 1,1,1,1) with (r5, r1) = (2,1), by hand and did not get a proof; the 6-word core above is the natural target.

## 5. What to lift to the engine

- The number of complete rows needed is not bounded: the cap grows with the leaf sizes. If the law holds, no bounded join design exists; "r rows of each class" in one node would need 5(2r + 1) words.
- The hexagon lemma alone gives nothing new: it is already implied by the hexagon constraints inside one engine node (u, v, p, q), which is the depth-2 tree that stays feasible.
- The missing inference is the count over many complete rows together with the balance of each covering word. I cannot yet write it as a linear inequality on measures, because the unit of account is not identified. The form to aim for is: for a word w covering a row in leaf colour a, (number of complete rows of A_5 ∪ A_g on which w must leave u's colour) ≤ (what the leaf rows of g and a can absorb), averaged over rows.

## 6. Earlier item in this run: the transfer test

Before round 3 the lead asked for the "transfer" test on the star with centre (tree of L-QD's S4 certificate, plus D(0,0) ≤ θλ). It is FEASIBLE at θ = 1/1000 (15 s), 1/200 (101 s) and 1/50 (53 s). At word level with D(0,0) = one row the tree is SAT for leaves (3,3,3,3), N = 78, and the decoded words pass a brute-force check; it is UNSAT for leaves (2,2,2,2) with or without the centre row. Records in `transfer.jsonl`; details in TPROOF 9.7.

## 7. Stopped or not done

- Several grid queues were stopped and re-ordered by me as the hypotheses changed; decided points are cached, so nothing was lost.
- Waiting shells were killed by the harness at their time limit on several occasions; no computation was lost.
- The row-level minimisation at N = 36 was stopped as too slow.
- The mechanism analysis at N = 54 (three rows per class) was not done.
- CNF and proof files were not kept (the largest is 150 MB); every record has the header and CNF md5 and can be regenerated.

## 8. Files (all in `prover/lanes/LQT/`)

- **Encoder and checks:** `fam.py` (md5 f9d79c2f…), `fam_bf.py`, `pm_fact.py`.
- **Drivers:** `fam_full.py`, `fam_ladder.py`, `fam_sets.py`, `fam_rolecore.py`, `fam_core.py`, `fam_pattern.py`, `fam_inv.py`, `fam_nobal.py`, `fam_backbone.py`.
- **Model analysis:** `fam_mech.py`, `fam_dev.py`, `fam_show.py`; `fam_tables.py` regenerates the tables.
- **Records:** `fam_full.jsonl`, `fam_ladder.jsonl`, `fam_sets.jsonl` (75 decided sets, with the SAT words), `fam_rolecore.jsonl`, `fam_core.jsonl`, `fam_pattern.jsonl`, `fam_inv.jsonl` (38 constraint tests), `fam_nobal.jsonl`, `transfer.jsonl`.
