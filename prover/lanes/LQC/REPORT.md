# L-QC report (saved by the lead; the lane could not write this file)

## Lead notes (28 Nov 2026, 07:18 UTC)
- **Status of everything below: certified by the lane, unrefereed.** `CPROOF.md` (the cut rule with the support free, the cube theorem) has not been refereed.
- **Result:** class (b) has 532,556 classes; 516,764 (97.0 %) lie in 3,559 certified cubes at depth 1; 345 are FEASIBLE at depth 1 (engine verdict, 12 realised as explicit words); 6 capped; 15,441 not processed. A sample of 53 residue classes: 39 killed at depth 2.
- **Lead check of the census, independent (own program, lane's `census.c` not read):** `LQC/lead/leadcensus.c` counts the orbits by Burnside's lemma over all 1440 group elements: sum of fixed points 766,880,640, **orbits 532,556**, remainder 0. Equal to the lane's count. This checks the total only, not the forcing / non-forcing division and not the list file.
- **Not checked by the lead:** the cube certificates, the cover count, `cqverify.py`.
- **Why this matters for the crux:** a cube leaves cells free, so a cube certificate holds for every mass on the free cells, including a single row. That is the robustness which per-support certificates lack (see the correction in `LEAD_PM/NOTE4.md`).

---

# L-QC report: class (b) of Q′ in bulk. 28 Nov 2026, 07:15 UTC. Nothing committed.

**Outcome in one paragraph.** Class (b) has exactly 532,556 classes. A universal depth-1 engine with cube learning now exists, with an independent verifier. 3,559 certified cubes cover 516,764 classes (97.0 %). 345 classes are FEASIBLE at depth 1 (explicit list), 6 are undecided at the time cap, and 15,441 were not processed. Class (b) is not closed, and neither is Q′.

**One thing you must do by hand.** The harness refused to let me write `lanes/LQC/REPORT.md` (it blocks report files from sub-agents). This hand-back is the report; please save it there. `CPROOF.md`, all `results_*.jsonl`, the residue files and the script outputs (`final_count_out.txt`, `tables2_out.txt`, `summ_out.txt`, `forcing_table_out.txt`) are in the lane.

Labels: Proved (hand proof), Certified (standard below), Evidence, Open.

**Standard for "Certified" (cubes).** The verifier `cqverify.py` (pure Python, no code shared with the engine) re-derives every cut clause, and every symmetric image used, from its integer multipliers. It rebuilds the CNF, CaDiCaL prints `s UNSATISFIABLE`, drat-trim prints `s VERIFIED`, the header equals the clause count of the file, and the md5 is recorded in `results_cert.jsonl`. A class is Certified killed if one of its members matches a certified cube. `CPROOF.md` is unrefereed.

## 1. Census (Proved reductions, two computed counts that agree)

With the full diagonal, total support means every off-diagonal cell lies on a directed cycle of the colour digraph, and non-sc leaves five shapes of strong components. `census.c` scans all 2³⁰ arc sets and keeps the minimum of each orbit; it also counts orbits by Burnside's lemma over the 1440 group elements. Both counts agree in every category.

| Shape | Non-forcing classes | Forcing classes |
|---|---|---|
| {6} | 85,157 | 444,498 |
| {5,1} | 2,778 | 0 |
| {4,2} | 61 | 0 |
| {4,1,1} | 61 | 0 |
| {2,2,2} | 1 | 0 |
| all | 88,058 | 444,498 |

- The earlier rough figure of 0.4 million forcing classes was low by about 10 %.
- The non-forcing list equals L-QH's 88,058 as a set after canonicalisation (only 13,114 of L-QH's stored masks are minimum images).
- The list is `classb_all.bin` (md5 b00846a8…).

## 2. What was built

- **`cq.py`, the universal depth-1 instance of DPROOF §7.** The 36 support cells are Boolean variables. There are 150 coverage labels (a,b,c), each existing only when s(a,b) holds, giving 49,536 variables and 313,650 base clauses. Cuts are exact integer Farkas certificates over one or several labels coupled through D.
- **Every cut clause is valid for every support.** Its guards are ¬s on cells with ζ > 0 and on the base cells of the labels used, and +s where g₀ > 0. They are computed from the multipliers on all 36 cells. Symmetric images are added lazily, and each one is listed and re-derived by the verifier.
- **`cover.py`, the cover loop.** It picks an uncovered class, kills it, shrinks the UNSAT core over the support literals to a cube, and marks every class with a member in the cube.
- **Deviation from the brief:** I used the exact census list instead of a master SAT formula. This gives exact counts; no master-UNSAT certificate exists, and none is due while the cover is incomplete.
- **`cqverify.py`, `certify.py`:** batch certificates as described above.
- **`covercheck.c`, `final_count.py`:** an independent recount of covered classes with its own group code, using only cubes in certified batches.
- **`CPROOF.md`:** the cut rule with the support free (with proof), the CNF, the truth assignment of a real configuration, the cube theorem, the symmetry argument for classes, and the census reductions.

**The design choice that made cubes large.** With the first version, any type over an absent cell with g > 0 forced that cell into the cube; a cube then covered about 5 classes. In the final version, types over absent cells that the model's P or R already forbids may carry g > 0. Cubes then have a median of 17 fixed off-diagonal cells out of 30, and a typical cube from the long run matches about 5,000 classes (maximum 71,024). A large cube is usually refuted by different labels on different completions, not by one label.

## 3. Validation and negative controls

- **(i) L-QD's sample of 200.**
  - All 175 depth-1 kills are reproduced (173 at a 60 s cap, two more at 150 s).
  - All 9 FEASIBLE verdicts are reproduced; no L-QD-FEASIBLE support was killed.
  - Of L-QD's 16 capped supports: 10 killed, 5 FEASIBLE (30, 38, 39, 42, 57), 1 still capped (the 2+2+2 matching support).
- **(ii) Cut clauses on real words** (`cutval.py`, using the verifier's clauses; final pool of 117,931 clauses).
  - 115 configurations from L-QB's families: 6.9 million clause evaluations, 0 false.
  - 100 random configurations: 11.8 million evaluations, 0 false.
  - The whole universal CNF plus all 117,931 cut clauses is satisfied by each of 15 explicit depth-1 word realisations (3 from L-QD, 12 from this lane).
- **(iii) Negative controls, all caught** (`negctl.py`, `results_negctl.jsonl`).
  - A ¬s guard, a +s literal, or a ¬G guard removed from the engine's clause: rejected (clause differs from the one derived from integers).
  - ζ deleted so that Z = 0 and c_λ = 0: side condition fails.
  - Negative ζ, negative ω: sign check fails.
  - One α changed by 1: rejected.
  - A cube equal to a support that is FEASIBLE at depth 1: CNF is SATISFIABLE, nothing certified.
- **Semantic controls in `cutval.py`.** Dropping the ¬s guards makes 2.7 million evaluations false on real families; dropping ¬G makes 2,530 false; dropping +s makes 16,408 false. So each guard type is needed.
- **A real catch.** One batch came out SATISFIABLE. A worker I had killed before its first checkpoint left 18 cubes in the cube file with no pool behind them. I discarded them (`cubes_six2_discarded_stale.jsonl`), re-certified the batch, and `cover.py` now moves such files aside on a fresh start.
- **Cross-engine test of the cube rule** (`cubetest.py`). For 30 random cubes I took a random other support in the cube and ran L-QD's engine on it: 18 INFEASIBLE, 12 capped at 30 s, 0 FEASIBLE.
- **Consistency.** None of the 345 classes with a FEASIBLE verdict is matched by any certified cube. A feasible LP satisfies every valid cut, so a collision would have meant a bug.
- **Vacuous test.** None of L-QB's 115 families is covering or depth-1 complete for its pair of record, so they cannot contradict a cube (`famtest.py`).

## 4. The cover (Certified)

3,560 cubes were learnt; 3,559 lie in 21 certified batches (one cube learnt after the last checkpoint was dropped). The CNFs have 334,670 to 435,065 clauses; total CaDiCaL time was 2,204 s and drat-trim 3,097 s.

| Shape, forcing | Classes | Certified killed | FEASIBLE at depth 1 | Capped | Not processed |
|---|---|---|---|---|---|
| {6}, non-forcing | 85,157 | 79,232 | 216 | 5 | 5,704 |
| {6}, forcing | 444,498 | 434,751 | 10 | 0 | 9,737 |
| {5,1} | 2,778 | 2,697 | 81 | 0 | 0 |
| {4,2} | 61 | 42 | 19 | 0 | 0 |
| {4,1,1} | 61 | 42 | 19 | 0 | 0 |
| {2,2,2} | 1 | 0 | 0 | 1 | 0 |
| all | 532,556 | 516,764 | 345 | 6 | 15,441 |

- The independent recount gives 516,764; the driver's own bookkeeping gives 516,760. The 4 extra come from cubes learnt just after a checkpoint.
- The shapes other than {6} are fully decided at depth 1, except the matching support (capped at 300 s here; L-QD certified it at depth 2).
- Meaning of a kill: no member of the class is the support of the minimum-agreement non-sc pair of a covering RF family, for any N.

**Rate (one worker, process CPU; the machine ran at load 4 to 8 from other lanes, so each process got 50 to 75 % of a core).**

| Process CPU | Cubes | Classes covered by this worker |
|---|---|---|
| 600 s | 381 | 326,735 |
| 1,800 s | 1,122 | 431,308 |
| 3,600 s | 1,830 | 470,261 |
| 7,200 s | 2,572 | 492,325 |

- The last hour of that run used an order that takes hub-like supports first, which targets hard classes.
- Certification cost grows with the pool: 1.8 s per cube for the long run, 0.2 s per cube for a fresh pool.
- So the tail was run in short fresh-pool epochs (`epochs.sh`). Four epochs of about 410 CPU-seconds processed 332 supports, learnt 312 cubes, covered 2,375 new classes and found 20 FEASIBLE. Each epoch certified in 30 s.

**Extrapolation (Evidence).**
- Across the last five fresh-pool runs, 410 random open classes were processed.
  - Non-forcing: 130 killed, 23 FEASIBLE (15 %).
  - Forcing: 255 killed, 2 FEASIBLE (0.8 %).
- Applied to the 15,441 open classes, this predicts about 900 more FEASIBLE classes (roughly 400 to 2,000). The total depth-1 residue would then be about 1,300 classes, or 0.25 % of class (b).
- Finishing the cover should take 8 to 20 CPU-hours. Assumptions: the tail yield falls from 1.4 to about 0.5 new classes per CPU-second, and each FEASIBLE verdict costs 10 to 40 s.

**Job to finish the cover (8-core PC, about 2 hours).**
```
cd prover/lanes/LQC
gcc -O2 -shared -fPIC -o covlib.so covlib.c; gcc -O2 -o covercheck covercheck.c
for s in A B; do nohup ./epochs.sh $s 3 40 400 & done
for s in C D E F G H; do nohup ./epochs.sh $s 1 40 400 & done
python3 final_count.py small ab20 six2 fs unk opensample $(ls -d state_ep* | sed 's/state_//')
```
- Each epoch is a fresh engine with a 400 s CPU budget and a 60 s cap per support.
- It skips classes already inside a cube or already FEASIBLE in any earlier run (it reads the other `state_*/status.npy` files), and then certifies itself.
- Resume: finished epochs are skipped. An interrupted epoch restarts from its 5-minute checkpoint, or from scratch if there is none.
- Stop when the `done` lines of new epochs report 0 supports processed.

## 5. Forcing sample (Phase 0)

- I drew 295 forcing supports, stratified by number of cells and by whether the off-diagonal part lies in an anti-block mask (`forcing_sample.json`, seed 811).
- **All 295 are killed at depth 1 and lie inside certified cubes.** 248 were covered by the main runs; 47 were killed directly.
- **Shortfall against the brief:** L-QD's existing engine was run on only 64 of them (45 s cap): 44 INFEASIBLE, 20 capped, 0 FEASIBLE. The universal engine killed all 64. I stopped the old engine there because the universal engine implements the same design L1 and was validated against it on 200 supports.
- **Answer to your question:** the forcing part behaves better than the non-forcing sample. Dense supports die in very large cubes.
- Forcing classes that resist depth 1 do exist: 10 are known, all with at most 18 cells.

## 6. The residue (Phase 2)

- **Explicit list:** `residue_depth1_feasible.json` holds the 345 classes with canonical mask, shape, forcing flag, cells and vertex cover number. `residue_unknown.json` holds the 6 capped ones; `residue_open.bin` the 15,441 unprocessed masks.
- **FEASIBLE verdicts are Evidence** (an LP relaxation with tolerance). Twelve were realised as explicit words at N = 24 to 144 and checked by brute force: balance, exact support, coverage of every label, RF on every triple (u,v,w), rule of record on (u,w) and (v,w). Files are in `words/`.

**Depth-2 designs of DPROOF §6.4 on a stratified sample of 53 residue classes** (L-QD's engine; caps 60 s for RG and 90 to 120 s for L2g, wall clock under load):

| Stratum (shape, vertex cover number) | Tested | Killed by RG | Killed by L2g | Not killed |
|---|---|---|---|---|
| {5,1}, 2 | 11 | 11 | – | 0 |
| {5,1}, 3 | 6 | 6 | – | 0 |
| {4,1,1}, 2 | 9 | 8 | – | 1 capped |
| {6}, 3 | 9 | 7 | 0 | 2 capped |
| {6}, 2 | 11 | 0 of 3 | 7 of 11 | 4 capped |
| {4,2}, 2 or 3 | 4 | 0 | 0 | 4 capped |
| Stars with centre (3, 4, 5 leaves) | 3 | 0 | 0 | 4-leaf: RG FEASIBLE; others capped |

- 39 of 53 are killed at depth 2. All 39 certificates pass L-QD's verifier (an unchanged copy in `ext/`): every cut and image re-derived, UNSAT, DRAT VERIFIED. They are in `p2certs/` and listed in `residue_depth2_killed.json`. Designs RG and L2g themselves are unrefereed.
- "Capped" is not "resists". Only the 4-leaf star with centre is FEASIBLE under RG, which agrees with L-QD.
- Not run: depth-2 on the other 292 residue classes. The command is `python3 run_p2.py residue_depth1_feasible.json results_p2_depth2.jsonl 120 180`, then `MAXN=400 ./verify_p2.sh`. RG kills take 6 to 50 s each.

## 7. Structure of the residue (Phase 3; observations and conjectures only)

Vertex cover number here means the least number of colours meeting every off-diagonal cell (1 for a star).

| Vertex cover number | Classes | Certified killed | FEASIBLE | Capped | Open |
|---|---|---|---|---|---|
| 1 | 3 | 0 | 3 | 0 | 0 |
| 2 | 674 | 429 | 245 | 0 | 0 |
| 3 | 83,402 | 76,779 | 96 | 6 | 6,521 |
| 4 | 437,928 | 429,409 | 1 | 0 | 8,518 |
| 5 | 10,549 | 10,147 | 0 | 0 | 402 |

- **The resistant supports are hub-like and sparse.** 248 of the 345 have all off-diagonal cells on at most two colours. All 345 have at most 24 cells.
- I found no simple rule that separates the 245 resistant two-hub classes from the 429 killed ones; counts of pendant leaves correlate but do not decide.
- "Vertex cover number at least 4 implies killed at depth 1" is false: one forcing class with 18 cells is a counterexample (class 84562).
- **Conjecture 1.** Every class (b) support with at least 25 cells is refuted at depth 1. Status: 77,405 of 77,598 Certified, 193 open, none FEASIBLE.
- **Conjecture 2.** Every forcing class (b) support with at least 19 cells is refuted at depth 1. Status: 422,377 of 426,967 Certified, 4,590 open, none FEASIBLE.
- **Conjecture 3.** Every depth-1-resistant class other than the three stars with centre is refuted by RG or L2g. Evidence: 39 of 50 sampled, none FEASIBLE, 11 capped.
- **Suggested single statement.** A two-hub lemma in the style of S3, S4, S5: supports inside diagonal ∪ H×[6] ∪ [6]×H with |H| = 2, with ordering hypotheses on the leaf weights obtained by renaming leaves of the same attachment type. That family holds 245 of the 345 known resistant classes. I did not attempt it.

## 8. Not done, and caveats

- The cover is incomplete: 15,441 classes were never processed, so the residue is exact only for the shapes other than {6} and for vertex cover number at most 2.
- No universal depth-2 instance was built; depth 2 was run per support on 53 classes only.
- Six capped classes remain: the matching support and five non-forcing classes of shape {6}.
- The census rests on one program with two counting methods, plus agreement with L-QH on the non-forcing part. The forcing list has no second implementation.
- Hypothesis (i) of the kills is used only for the pairs (u,w) and (v,w); RF only on triples (u,v,w).
- Caps are CPU time of the process, except for L-QD's engine, which uses wall clock.
- For a few minutes at a time a third process of mine overlapped the two heavy ones (short analyses and the final recount).
- To re-run the cube certificates: `python3 certify.py TAG 250` regenerates each batch from `state_TAG/pool.pkl` and `cubes_TAG.jsonl`.

## Files (`/home/user/erdos811-workspace/prover/lanes/LQC/`)

- **Soundness:** `CPROOF.md`
- **Census:** `census.c`, `census_out.txt`, `classb_all.bin`
- **Engine and cover:** `cq.py`, `cover.py`, `epochs.sh`, `covlib.c`
- **Verification:** `cqverify.py`, `certify.py`, `results_cert.jsonl`, `covercheck.c`, `final_count.py`, `final_count_out.txt`, `tables2_out.txt`, `cubes_certified.txt`
- **Records:** `results_cover_*.jsonl`, `cubes_*.jsonl`, `state_*/`, `summ_out.txt`
- **Validation:** `results_lqd_sample_univ*.jsonl`, `cutval.py`, `results_cutval_*.jsonl`, `negctl.py`, `results_negctl.jsonl`, `cubetest.py`, `results_cubetest.jsonl`, `famtest.py`
- **Forcing sample:** `forcing_sample.json`, `forcing_table_out.txt`, `results_forcing_L1_dq.jsonl`
- **Residue:** `residue_depth1_feasible.json`, `residue_unknown.json`, `residue_open.bin`, `results_p2_depth2.jsonl`, `residue_depth2_killed.json`, `p2certs/`, `ext/`, `realise_c.py`, `results_realise.jsonl`, `words/`
- **Scratch:** `/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/` (125 MB, logs only)
