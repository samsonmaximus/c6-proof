# L-QC round 2 report (saved by the lead; the lane could not write this file)

## Lead notes (28 Nov 2026, 12:07 UTC)
- **Status: certified by the lane, unrefereed.** REF_34 is refereeing the depth-1 part (CPROOF sections 0 to 8, census, cube cover). CPROOF sections 9 and 10 (universal depth 2: RG, RGL, S) are not under referee yet. Not checked by the lead.
- **Numbers:** 522,325 of 532,556 classes certified killed at depth 1 or 2 (98.08 %). Known depth-1 residue 399, of which 295 fall at depth 2; 104 left; 10 undecided; 10,117 classes not processed at any depth. The two cover workers are still running as background processes.
- **Read the "left" lists together with the other lanes:** of the classes this report lists as left, L-QR round 3 has closed 1, 2, 3, 11, 12, 23 (and 17, 19, 53) with its region trees; the three stars with centre (classes 0, 61, 2839) are closed by L-QD (ref1) and L-QT round 4. A consolidated list of what is open across all lanes does not exist yet; it is the next thing to produce.
- **Engine defect found by the lane's own consistency check and fixed:** a FEASIBLE verdict could be wrong for designs with conditional words (two classes reported FEASIBLE were inside a certified cube). Kills are not affected (every clause is re-derived and DRAT-checked). FEASIBLE verdicts of S and RGL before 11:20 UTC were rerun.
- **Ten classes are realised by explicit words at the level of design RG** (first words and row groups), so that design cannot exclude them; other designs did for seven of them.
- **The feasible D of the resisting two-hub classes are again nearly split-compatible**, with the defect on one pair of cells joining the hub to one leaf.

---

# L-QC round 2 — hand-back (28 Nov 2026, 12:06 UTC)

## 1. Headline

Class (b) is NOT closed. Task 1 is not finished: 10,693 classes are still unprocessed at depth 1, and the two epoch workers are still running. Three universal depth-2 instances exist and certify: RG (row groups), RGL (RG plus the 360 L2g conditional words) and S (your suggestion, L-QR's tree with trigger g = c for all 30 first words).

- **Certified killed at depth 1 or depth 2: 522,325 of 532,556 classes (98.08 %).**
- Depth-1 residue so far: 399 classes that are FEASIBLE at depth 1. Of these, 295 are now Certified killed at depth 2: 155 first by RG, 8 first by RGL, 132 first by S.
- Of the other 104, 10 are realised as explicit words that satisfy everything design RG uses (all three stars and the seven two-hub classes of shape {4,1,1}). 33 resist at engine level only, and 61 were not run at depth 2.
- Two-hub family (245 classes in the residue): 215 Certified killed, 30 left.
- An engine defect in FEASIBLE verdicts of the designs with conditional words was found by a consistency check and fixed (section 5). No certificate is affected.

## 2. Labels

**Certified** (cuts re-derived from integers by `cqverify.py`, every derived clause equal to the engine's clause, CaDiCaL UNSAT, drat-trim VERIFIED, header = clause count, md5 recorded):

| batch | design | cubes | CNF header | md5 of the CNF |
|---|---|---|---|---|
| depth 1, 43 batches | L1 | 4,681 | (round-1 format) | in `results_cert.jsonl` |
| rgtest 0..8 | RG | 9 | p cnf 130725 702273 | 05296f4e38ab21dfe50340c5c4e09af0 |
| rg 0..92 | RG | 93 | p cnf 130809 736751 | f2e6b951a1ad21b351371e85c8a5483e |
| rgl 0..6 | RGL | 7 | p cnf 736603 3677287 | 5d1902186234eac8b56aa44aea3fe1d3 |
| s6 0..59 | S | 60 | p cnf 383226 1942954 | e70e216f1efdca2fd5276960b603ccfc |
| s6 60..89 | S | 30 | p cnf 383196 1953996 | c9056857e86bc361b1310bc84679c2ad |
| s7 60..91 | S | 32 (30 repeat s6, 2 new) | p cnf 383198 1968040 | a21f1ba18062cab238dcf323410d520f |

**Proved (my text, unrefereed):** soundness of the universal instances, `CPROOF.md` sections 9 (RG) and 10 (RGL; 10.7 covers the key sets S and SP; 10.8 lists the certificates and the defect). Sections 0–8 are untouched (md5 of that part a20980bc6f64f6c9c4944df174e39182). Sections 0–9 alone had md5 1879551ca74584e30d331e3748d2661f before section 10 was appended. The file now has md5 31c80b09be09f14986dfdb8672cd55c1.

**Evidence:** every FEASIBLE and UNKNOWN verdict; the explicit words (checked by two independent word-level programs, but they are not RF families — they satisfy only the conditions design RG uses); the row-group probe `rg7probe.py` (float LPs, nogood clauses not certified).

**Open:** class (b), Q′, #811.

## 3. Task 1 — depth-1 cover (not finished)

Count of 10:45 UTC (`final_count.py`, tags in `final_tags.txt`: 6 round-1 runs and epochs 1–11 of slots A and B):

| shape, forcing | classes | Certified killed | FEASIBLE at depth 1 | UNKNOWN (60 CPU-s) | not processed |
|---|---|---|---|---|---|
| {6}, non-forcing | 85,157 | 80,569 | 268 | 7 | 4,313 |
| {6}, forcing | 444,498 | 438,102 | 12 | 4 | 6,380 |
| {5,1} | 2,778 | 2,697 | 81 | 0 | 0 |
| {4,2} | 61 | 42 | 19 | 0 | 0 |
| {4,1,1} | 61 | 42 | 19 | 0 | 0 |
| {2,2,2} | 1 | 0 | 0 | 1 | 0 |
| all | 532,556 | 521,452 | 399 | 12 | 10,693 |

By vertex cover number of the off-diagonal graph (classes / killed / FEASIBLE / UNKNOWN / not processed):
- 1: 3 / 0 / 3 / 0 / 0
- 2: 674 / 429 / 245 / 0 / 0
- 3: 83,402 / 78,220 / 150 / 10 / 5,022
- 4: 437,928 / 432,357 / 1 / 2 / 5,568
- 5: 10,549 / 10,446 / 0 / 0 / 103

Consistency: 0 classes with a FEASIBLE verdict lie inside a certified depth-1 cube.

- **Why it is not finished.** The tail is thin: median 2 new classes per cube, about 8 CPU-s per cube. The machine ran at load 6 to 9 on 4 cores, so one 400 CPU-s epoch took about 24 minutes of wall time. The remainder needs roughly 3,000 more cubes, 7 to 9 CPU-hours.
- **The residue is growing.** It went from 345 to 399 classes; all 54 new ones have shape {6} and vertex cover number 3, and 12 forcing classes are now in it. Expect several hundred more by the end.
- **Design S does not shorten this tail.** A 180 CPU-s test on unprocessed classes gave 3 kills covering 1 to 3 classes each (cold pool). The test run was discarded and is not counted.
- **Depth-2 cubes help a little.** The certified depth-2 cubes cover 576 of the 10,693 unprocessed classes and 2 of the 12 UNKNOWN. Combined (`combined.py`): 522,325 Certified killed, 104 FEASIBLE at depth 1 and not killed, 10 UNKNOWN, 10,117 not processed at any depth.
- **The workers are still running.** `./epochs.sh A 3 60 400` and `./epochs.sh B 3 60 400` were at epoch 14 when last checked; each epoch certifies itself. To stop them: `pkill -f epochs.sh; pkill -f "cover.py ep"`. To refresh the table: `python3 final_count.py $(cat final_tags.txt) <new ep tags>`. The MERGE list inside `epochs.sh` ends at epoch 40; I did not edit the script while it runs.

## 4. Task 2 — universal depth 2

| design | what it adds to depth 1 | variables | base clauses | engine |
|---|---|---|---|---|
| RG | 60 join nodes (u,v,w,w′) for two words chosen on ONE row of a diagonal cell | 130,716 | 680,970 | `cq2.py`; `cq3.py` with `CONDS=0` |
| RGL | RG + 360 conditional words (L2g keys: g ∉ {a,c}, c3 ∉ {g,a,c}), each with a 3-word and a 4-word node | 736,596 | 3,637,650 | `cq3.py` |
| S | 150 conditional words with g = c, every c3 ≠ c; row-group joins not used in cuts | 383,166 | 1,912,920 | `cq3.py`, `KEYS=S JOINS=0` |

The universal CNF is practical in all three: the engine builds in 10 to 17 s, and a certificate check takes 45 s (RGL, 1 cube) to 10 minutes (RG, 93 cubes). The cost is the cut loop. The per-support fallback (`run_p2.py`) was therefore not used. The key set SP (750 keys) is implemented in engine and verifier but was not run.

**Depth-2 status of the 399 residue classes** (`depth2_table.py`, rows in `residue_depth2.json`):

| shape, vertex cover number | Certified by RG | first by RGL | first by S | words at RG level | resists (engine) | not run |
|---|---|---|---|---|---|---|
| {4,1,1}, 1 (star) | 0 | 0 | 0 | 1 | 0 | 0 |
| {4,1,1}, 2 | 11 | 0 | 0 | 7 | 0 | 0 |
| {4,2}, 2 | 0 | 0 | 0 | 0 | 1 | 0 |
| {4,2}, 3 | 0 | 0 | 0 | 0 | 15 | 3 |
| {5,1}, 1 (star) | 0 | 0 | 0 | 1 | 0 | 0 |
| {5,1}, 2 | 59 | 0 | 0 | 0 | 8 | 0 |
| {5,1}, 3 | 13 | 0 | 0 | 0 | 0 | 0 |
| {6}, 1 (star) | 0 | 0 | 0 | 1 | 0 | 0 |
| {6}, 2 | 5 | 8 | 132 | 0 | 6 | 8 |
| {6}, 3, non-forcing | 57 | 0 | 0 | 0 | 3 | 48 |
| {6}, 3, forcing | 10 | 0 | 0 | 0 | 0 | 1 |
| {6}, 4, forcing | 0 | 0 | 0 | 0 | 0 | 1 |
| all | 155 | 8 | 132 | 10 | 33 | 61 |

Per design, over the residue:
- **RG:** 155 Certified killed, 12 FEASIBLE, 26 UNKNOWN at 100 CPU-s (all 16 classes of shape {4,2} that were run are among them), 206 not run.
- **RGL:** 9 Certified killed, 2 UNKNOWN at 600 CPU-s (class 2869 and class 1), 388 not run. It killed all seven shape-{6} two-hub classes that L-QD's per-support L2g had killed, at 4 to 286 CPU-s each. I stopped it after your message.
- **S:** 144 Certified killed, 6 FEASIBLE, 16 UNKNOWN at 200 CPU-s, 233 not run. On the shape-{6} two-hub classes it is by far the best design: 92 cubes in about 33 CPU-minutes, typically 1 to 20 CPU-s per kill, with cubes of 18 to 25 off-diagonal literals covering up to 1,167 classes each.
- S and the L2g keys are incomparable. With the fixed engine every S-FEASIBLE verdict is a class RGL did not kill, but RGL killed classes that S left UNKNOWN (for example 4073).

**Explicit words for classes FEASIBLE under RG** (`rg7probe.py`, files `words/c_<mask>_RG7_N*.json`). The joint 7-word measure of a diagonal row group can be infeasible for the engine's Boolean model even when the ten pairwise joins are feasible. The probe excludes such models with nogood clauses and takes the next one. Result:

| class | shape | cells | N | words | nogoods needed |
|---|---|---|---|---|---|
| 0 (3-leaf star with centre) | {4,1,1} | 12 | 216 | 54 | 1 |
| 1 | {4,1,1} | 11 | 216 | 50 | 1 |
| 2 | {4,1,1} | 12 | 288 | 54 | 0 |
| 3 | {4,1,1} | 13 | 216 | 58 | 0 |
| 10 | {4,1,1} | 12 | 144 | 54 | 2 |
| 11 | {4,1,1} | 12 | 144 | 54 | 1 |
| 12 | {4,1,1} | 13 | 216 | 58 | 0 |
| 23 | {4,1,1} | 14 | 216 | 62 | 0 |
| 61 (4-leaf star with centre) | {5,1} | 14 | 144 | 62 | 6 |
| 2839 (5-leaf star) | {6} | 16 | 72 | 70 | 3 |

Each file passes `realise_rg.check`, which uses the words only: balance, exact support, (u,v) non-sc, a word for every label, coverage, one common row per diagonal colour, no rainbow hexagon on (u,v,w), (u,w,w′), (v,w,w′), and the rule of record on (u,w), (v,w), (w,w′) within a row group. For these ten classes design RG fails as a design, even with the joint row-group measure. Classes 63, 64 and 81 (shape {5,1}, two hubs) have a model whose joint relaxation is feasible, but no integer words were found at N ≤ 288 in 120 s per attempt; that remains an engine verdict. Words at the level of S or RGL were not attempted (no realiser for conditional words exists yet).

## 5. Validation and negative controls

- **Verifier regressions.** After each of the three extensions, the depth-1 batch `unk 0..5`, the RG batch `rgtest 0..8` and the RGL batch `rgl 0..0` regenerate CNFs with the md5 of record (`regress.py`). Earlier verifier versions are kept in `old/`.
- **Whole RG CNF on real words** (`cutval.py --rgwords`): on the 11 word files (10 supports), 0 of 680,970 base and join clauses and 0 of 53,713 certified cut clauses are false. Without the negative support literals, 6,826 to 9,640 cut clauses per file become false.
- **End to end** (`negctl2.py`, control P): the RG certificate with its cube replaced by a realised support is SATISFIABLE, as it must be.
- **Random words** (`cutval.py --random`):
  - RG: 2,527,560 clause evaluations, 0 false; with the five words of a diagonal cell on independent rows, 5 false, so the one-row requirement is needed.
  - RGL: 1,664,340 evaluations with 14,166 conditional words, 0 false; 117,791 false without the trigger literal.
  - S: 1,139,680 evaluations, 0 false; 50,664 false without the trigger literal.
- **Data-level controls** (`negctl2.py`), all rejected on RG, RGL and S certificates: existence literal of a join deleted, guard ¬G12 deleted, a1 raised, a1 and a2 exchanged, negative w, design flag removed, trigger literal deleted, conditional node renamed.
- **A control that is NOT sensitive.** Conditional words that avoid their colour on every row with u = v = g gave 0 false clauses, although 755 of 794 conditional cuts use that requirement. On random words other literals are true anyway. The requirement rests on Lemma 10.1 alone.
- **Consistency of FEASIBLE verdicts against certified cubes of the same design.** RG: 13 classes, 0 inside a cube. S: 13 classes, **2 inside a certified S cube**. Cause: the feasibility LP of `cq3.py` let a first word p carry mass on a trigger type (g,g,g) whose Boolean was false, i.e. rows with u = v = p = g without the conditional words. Fixed at 11:20 UTC. Cuts and kills are not affected, since every clause is re-derived and DRAT-checked. All 13 S-FEASIBLE verdicts were rerun: 2 KILLED (the two classes, 2889 and 2998), 6 FEASIBLE, 5 UNKNOWN. Both stars 0 and 2839 moved from FEASIBLE to UNKNOWN at 200 CPU-s. RGL had produced no FEASIBLE verdict.

## 6. Task 3 — two-hub family (245 residue classes)

No separate restricted instance is needed: a cube's negative literals outside the family are satisfied by every support of the family (CPROOF 10.5). Result over RG, RGL and S:

| shape | classes | Certified killed | left |
|---|---|---|---|
| {4,1,1} | 18 | 11 (RG) | 7, all with explicit words at RG level |
| {5,1} | 67 | 59 (RG) | 8 |
| {4,2} | 1 | 0 | 1 |
| {6} | 159 | 145 (5 RG, 8 RGL, 132 S) | 14 |

The 30 classes that are left:
- **Shape {4,1,1}** (7): classes 1, 2, 3, 10, 11, 12, 23. Under S, five are FEASIBLE (1, 2, 11, 12, 23) and two UNKNOWN (3, 10). Class 1 is also UNKNOWN under RGL at 600 CPU-s.
- **Shape {5,1}** (8): classes 62, 63, 64, 79, 80, 81, 129, 417. RG gives FEASIBLE for 63, 64, 81 and UNKNOWN for the rest; S gives UNKNOWN for the six that were run (129 and 417 were not).
- **Shape {4,2}** (1): class 2867, RG UNKNOWN, nothing else run.
- **Shape {6}** (14): S FEASIBLE for 2870; S UNKNOWN for 2841, 2842, 2868, 2869, 2958; not run: 2840, 2843, 2911, 2929, 4070, 4083, 4107, 4122.

**What the feasible D look like** (`twohub_table.txt`, line sums 1, total mass 6), for the six classes FEASIBLE under S:
- The diagonal carries 3.35 to 4.24 of the mass. Colours 4 and 5 are pinned with D = 1 in the shape-{4,1,1} cases.
- The off-diagonal mass sits in a directed 3-cycle or a 2-cycle inside the block {0,1,2} (or {0,2,3} for class 2), with 0.55 to 0.83 per arc.
- D is almost split-compatible. The mass outside the best split-compatible mask is 0.05 to 0.31 of 6, and it is carried by the single pair of cells joining hub 0 to the leaf outside the block: (0,3) and (3,0) with 0.02 to 0.15 each (for class 2870 also (0,4), (4,0), (0,5), (5,0)).
- The RG-level D of the realised classes have the same form.

**On your question whether these resist every bounded design.** I cannot say that. What I have:
- For the stars and the seven {4,1,1} two-hub classes, explicit words pass every RG condition, so no design made of first words and row groups can kill them.
- Five of the seven are FEASIBLE under S with the fixed engine.
- RGL is undecided on the one class tried.
- No word-level test of the conditional-word designs has been made. That test (a realiser for S or RGL) is the missing piece before growing trees further.

## 7. Not done, or not verified

1. Task 1: 10,693 classes not processed at depth 1; the 12 UNKNOWN were not retried with a larger cap; the final residue list does not exist yet.
2. Depth 2: 61 residue classes not run. Of these, 48 of shape {6} with vertex cover number 3 were found during this round, 8 are shape-{6} two-hub classes, 3 have shape {4,2}, and 2 are forcing. Every future depth-1 FEASIBLE class is also outstanding.
3. S was run on 166 of the 399 classes (the two-hub and star classes). RGL was run on 11. SP was not run. Shape {4,2} was only run under RG and stayed UNKNOWN there.
4. FEASIBLE under S or RGL is an engine verdict of a just-repaired engine; no words at that level.
5. `rg7probe.py` nogoods are float-LP based and not certified. Only its word files are checked independently.
6. CPROOF sections 9 and 10 are unrefereed. In 10.8 the row for batch `s7 60..91` stands below the table.
7. Certificate JSON files are in scratch, not in the lane directory (15 to 38 MB each). They are regenerated from `state_<tag>/pool.pkl` and `cubes_<tag>.jsonl` by `certify.py` with `ENGINE=cq3` and the right `KEYS`, `JOINS`, `CONDS` settings.
8. Run `rg` mixes cuts from `cq2.py` and from `cq3.py` (resumed with `CONDS=0`); both are re-derived by the verifier in the same batch.

## 8. Files (in `/home/user/erdos811-workspace/prover/lanes/LQC/`)

Nothing above 20 MB; no git used; lane directory 230 MB, scratch 244 MB.

- **Soundness:** `CPROOF.md` (sections 9, 10 new); `old/CPROOF_round1_a20980bc.md`, `old/CPROOF_round2_sections0-9_1879551c.md`.
- **Engines:** `cq2.py` (RG), `cq3.py` (RG, RGL, S, SP; md5 5469c23ad2ee65b47324fa4ec06d6476). `cq.py` unchanged.
- **Verifier:** `cqverify.py` (md5 f280738ce170ced37b50588a8cd123d3); earlier versions `old/cqverify_round1.py`, `old/cqverify_round2_rg.py`, `old/cqverify_round2_rgl.py`; `regress.py`.
- **Drivers and tables:** `cover.py`, `certify.py`, `epochs.sh`, `final_count.py`, `depth2_table.py`, `combined.py`, `twohub.py`.
- **Tests:** `cutval.py` (RG, RGL, S; `--rgwords`), `negctl2.py`, and the results `results_cutval_rgtest.jsonl`, `results_cutval_rgl.jsonl`, `results_cutval_rgl_negctl.jsonl`, `results_cutval_s.jsonl`, `results_cutval_rgwords.jsonl`, `results_negctl.jsonl`.
- **Realisation:** `realise_rg.py`, `realise_joint.py`, `rg7probe.py`, `results_rg7probe.jsonl`, `results_realise_rg.jsonl`, `words/c_*_RG*_N*.json` (11 files), `models/`.
- **Records:** `results_cert.jsonl` (all certified batches), `results_cover_{rg,rgl,s,s6,s7}.jsonl`, `cubes_{rgtest,rg,rgl,s6,s7}.jsonl`, `state_{rg,rgl,s,s6,s7}/`, `final_tags.txt`.
- **Residue:**
  - `residue_depth1_feasible.json` (399 classes; the round-1 list of 345 is `residue_depth1_feasible_round1.json`)
  - `residue_unknown.json` (12)
  - `residue_open.bin` (10,693 masks)
  - `residue_depth2.json` (399 rows with the verdict of each design and the word file)
  - `residue_open_after_depth2.bin` (10,117)
  - `covered_any_depth.bin`
  - `twohub_table.txt`, `twohub_resist.json`
