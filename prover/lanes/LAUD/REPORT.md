# L-AUD: master table of class (b), report (saved by the lead, 28 Nov 2026, 22:11 UTC)

## Lead notes (not part of the lane's report)
- An accounting audit: no certificate was re-verified; referee status is read from the referees' record files by md5.
- **Lead check of item 2:** `LQD/certs/t3_c21_00_11.json` has cell for cell the support of class 47637, no hypothesis, and REF_29's report lists it as ref1 (lines 47, 61, 91). Class 47637 is closed for finite families; L-QT told to stop work on it.
- Items 3 and 4 taken into the lead's files (consolidated list corrected; `classb_new_status.json` marked superseded). Item 5 (inconsistent lane tables) sent to L-QT.
- The census (532,556, byte-identical to the lane's list from an independent enumeration of all 2^30 cell sets) is the fourth independent count.

---

L-AUD report: master table of class (b), snapshot of 28 Nov 2026, 21:41–21:43 UTC

**Verdict.** No class falls through the cracks: every class is in a certified cube, has a named closure, or is in one of your lists. No closure has a support that is not the class's support. For finite covering families 352 classes have no closure; all 352 have sample-family certificate sets with matching supports. I re-verified no certificate; referee status is read from the referees' record files, matched by md5 of the file content.

## Counts

| | classes |
|---|---|
| Class (b), own enumeration | 532,556 |
| In a refereed cube (REF_34 or REF_38) | 526,441 |
| Only in certified, unrefereed cubes | 5,681 |
| In no certified cube | 434 |
| – named finite closure, every file with a referee record | 80 |
| – named finite closure, unrefereed (8493, 8494) | 2 |
| – no finite closure (the open list) | 352 |

- **Census.** My enumeration scans all 2^30 cell sets and classifies each of the 778,084 orbit representatives from the definitions. The output is byte-identical to `classb_all.bin` (masks, shape, forcing flag, stabiliser order): 85,157 + 444,498 + 2,778 + 61 + 61 + 1.
- **Cube cover.** 10,706 cube lines in 201 files and 219 certification records, of which 218 are certified. REF_34 cubes alone cover 521,100.
- **Outside certified cubes.** 19 classes lie only in uncertified cubes (all s8 130..140); 415 lie in no cube at all.
- **Second cover method.** On 96 cubes (350,902 class matches) a check from the other side of the definition gave 0 differences.
- **Batches.** 37 have REF_34 records and 32 have REF_38 records with equal CNF md5; 149 are certified without a referee record; 1 is not certified (six2 0..231, superseded).
- **Link from cube files to certificates.** All 218 certified records pass a clause checksum against the snapshot cubes. The referees' own copies of the cube files equal the snapshot on all 69 refereed batches.
- **The 80 refereed named closures.** REF_37: 69; REF_35: 7 (classes 1, 2, 3, 11, 12, 23, 79); REF_29: 3 (0, 2839, 47637); REF_36: 1 (61).

## Discrepancies with your tallies

1. **Covered: 532,122, not 532,112.** The difference is 10 of the 104 named rows that certified s8 cubes also cover: 4455, 5278, 5480, 8503, 43891, 45660, 50665, 52614, 84562, 135999. This is harmless. Refereed 526,441 agrees exactly.
2. **Class 47637 is closed for finite families, but you and L-QT carry it as undecided / OPEN.** It is the {2,2,2} matching support, sample support 0 of L-QD. `LQD/certs/t3_c21_00_11.json` has exactly this support and no hypothesis; REF_29 re-certified it (md5 412ed79c…, "Matching support 2+2+2: ref1"). I found it through the field S; it is in no closure list.
3. **Seven stale statuses in `classb_residue_consolidated.json`.** Classes 10, 62, 63, 64, 80, 81, 129 are labelled "unrefereed"; all their files have REF_37 records.
4. **`classb_new_status.json` (20:40) is superseded.** It has 71 closed for sample families and 279 open. L-QT's `sf_closed_new.json` (21:27) has 346 closed and `sf_open_new.json` has 4 open (47651, 47637, 52146, 53192).
5. **The L-QT tables disagree with each other on three classes.**
   - 47651 is OPEN in `sf_open_new.json` and closed in `sf_closed.json` (rewritten 21:39, now 14 classes).
   - 52146 and 53192 have later AW+AVG records in `sf_new.jsonl` with 12 files each on disk, but are still in `sf_open_new.json`.
6. **The 41 undecided, now.** 10 are in certified cubes unk2 4..13 (unrefereed); 47637 is closed as in item 2; 30 have sample-family closures only.
7. **Survivor lists.** None of the 309 new survivors is in a certified cube; 18 are inside the uncertified cubes s8 130..140. The three lists (399, 309, 41) are disjoint and their masks equal the class list. All 295 "killed at depth 2" rows lie in refereed depth-2 cubes.

I found no class that you count as closed and that lacks a valid closure, so I sent no interim message.

## Open list: 352 classes with no closure for finite families

By shape: 280 of shape {6} non-forcing, 60 of shape {6} forcing, 12 of shape {4,2}. Masks, row strings and what was tried are in `open_classes.json`. No class is without a closure of any kind.

**C. Sample-family closure whose files all have REF_41 records (83).**
- 13 with REF_41's class-level verdict (Theorem 13.1): 2867, 2868, 5103, 5104, 5405, 47639, 47640, 47647, 47650, 49934, 55976, 55977, 55979.
- 70 closed by your average-word sweep with no hypothesis on t. REF_41 re-verified the files and confirmed the six-case sets, but gave no class-level verdict: 3043, 3044, 3046, 3047, 3048, 3089, 3091, 3092, 3094, 3095, 3098, 3099, 3163, 3202, 3203, 3210, 5179, 5180, 5182, 5183, 5186, 5187, 5189, 5190, 5191, 5192, 5478, 5482, 5483, 5484, 5485, 6437, 6441, 6445, 6520, 6528, 6905, 6909, 7004, 8231, 8233, 10125, 10505, 10519, 11429, 11430, 11431, 11655, 14082, 14083, 14084, 14085, 14086, 14329, 16630, 17018, 17024, 17030, 17040, 17046, 18320, 18325, 18330, 18335, 18342, 18356, 45658, 45686, 45860, 133525.

**B. Sample-family closure, unrefereed (269).**
- AW+pair, θ = 2.04 (63): 4256, 4682, 4892, 5113, 5119, 5125, 5131, 6322, 6329, 11384, 11389, 11390, 11394, 11399, 11400, 11830, 11836, 16516, 47652, 47653, 47665, 47684, 47688, 47693, 47694, 47725, 47729, 47731, 47787, 47860, 47922, 47995, 48016, 48236, 49935, 49943, 49945, 49972, 50037, 50065, 50123, 50153, 50451, 50490, 50873, 52143, 52144, 52147, 52150, 52154, 53202, 54260, 55522, 58621, 59760, 113293, 135996, 136058, 140181, 140223, 250763, 280956, 495372.
- AW+pair, θ = 1.02 (200): 4267, 4275, 4278, 4279, 4281, 4292, 4321, 4324, 4342, 4474, 4484, 4487, 4490, 4492, 4705, 4719, 4726, 4749, 4819, 5105, 5106, 5108, 5109, 5110, 5115, 5121, 5204, 5226, 5230, 5233, 5237, 5240, 5242, 5406, 5407, 5413, 5419, 5517, 5519, 5520, 5522, 5528, 5706, 6137, 6150, 6308, 6320, 6359, 6800, 6829, 6830, 6835, 7276, 7757, 7764, 8229, 8232, 8235, 8495, 9078, 9753, 11381, 11382, 11463, 11466, 11469, 11471, 11474, 11610, 11690, 16537, 16558, 16580, 16639, 16928, 16930, 43043, 43064, 43445, 43447, 43474, 43519, 43545, 43791, 43828, 43854, 43917, 47654, 47655, 47656, 47724, 47726, 47730, 47732, 47739, 47740, 47741, 47846, 47855, 47859, 47864, 48222, 48335, 48342, 48356, 48357, 48657, 48665, 49366, 49936, 49937, 49938, 49973, 49978, 49981, 49982, 50034, 50040, 50044, 50045, 50046, 50709, 50710, 50720, 50731, 50842, 50865, 50881, 51199, 51205, 51475, 52100, 52213, 52214, 52223, 52232, 52261, 52402, 52413, 52422, 52458, 52657, 52721, 52723, 52915, 52917, 52919, 53316, 53517, 53747, 54261, 54262, 54550, 54551, 54552, 54553, 54818, 55169, 55986, 55988, 55989, 59171, 63586, 63615, 64111, 64112, 69497, 70206, 76727, 80087, 80095, 84495, 133521, 133523, 135959, 135970, 135971, 135997, 136001, 140187, 140236, 140258, 142428, 142429, 142972, 143020, 143028, 143036, 143047, 143048, 143065, 143377, 143701, 143749, 143783, 250989, 251113, 277033, 423478, 434606.
- AW+AVG (3): 43443, 43458, 50129.
- 47651: `sf_closed.json` entry only, 24 files.
- 52146, 53192: `sf_new.jsonl` record only, in no closed table.

A structure check of the 348 round-6 file sets (346 tabled plus 52146 and 53192) found no issue. It checks: S cell for cell; only order hypotheses that are S-preserving transpositions, plus t-bounds; six average-word cases with the exact row; t-ranges that meet; complete pair or AVG parts. It re-derives no cut and runs no solver.

## Unrefereed, in summary (`unrefereed.json`)

- **Cubes.** 5,681 classes depend on unrefereed batches; 10 of them also have a refereed named closure (item 1).
  - The 149 unrefereed records are: PC epochs epC..epN (132), epZ_1, epY_1, epA/epB 23..26 (8), unk2 0..3 and 0..13, s8 0..59, 60..119, 120..128 and 120..129, rg3 0..1.
  - 5,504 classes have an unrefereed depth-1 cube; 177 rest on unrefereed depth-2 cubes alone (s8, rg3).
  - 2,884 classes have all their covering cubes in one batch, and a greedy smallest set covering everything is 136 batches, so nearly all must be refereed.
  - `REF_38/ver/todo3.jsonl` lists exactly these 149 with equal md5. That queue was running during the audit; my statuses are as of 21:43.
- **Named finite closures.** 8493 and 8494 (L-QT round 5 region covers, 22 files each, no referee record).
- **Sample-family closures.** The 269 classes of group B.
- **Uncertified cubes.** s8 130..140 cover 19 classes that are outside certified cubes (18 new survivors, and 3201, which has a refereed named closure).

## Other checks, all clean

- All 5,582 certificate files named `c<class>_*` have S identical to the canonical mask of that class; all 109 L-QR files `b<100000+class>_*` have S in that class.
- Every md5 given in `ns_closures.json`, `ns_reg_closed.json`, `sf_closed.json` and `sf_closed_new.json` equals the file on disk.
- The 133 PC certification records equal the merged records (md5 and header).
- The sample-support mapping in your note is correct, and the 200 sample supports are 200 distinct classes.
- No class with a FEASIBLE verdict at depth 1 lies in a certified depth-1 cube (910 such classes, live state files).
- Cubes s7 0..89 equal s6 0..89.

## Not checked

- Completeness of region covers and case splits for the L-QR classes, the Theorem 12.5 classes, 8493, 8494 and the `sf_closed.json` entries.
- Conformity of C1/C2 pairs with Proposition 12.2, and the averaging rows.
- The mathematics of the proof documents.
- Anything written after the snapshot: later s8 batches, later L-QT tables, REF_38's third queue, REF_42, REF_43.
- Whether class (b) is the right set.

Your 21:58 check-in included my working files. I made no commit and have since removed the two compiled binaries; `laud_run.sh` rebuilds them in scratch. A regeneration run in a fresh directory reproduced the JSON outputs and the master table byte for byte.

Files are in `/home/user/erdos811-workspace/prover/lanes/LAUD/`:
- master_summary.json
- open_classes.json
- unrefereed.json
- named_closures.json
- master_table.csv.gz
- cube_table.json
- cover_counts.json
- cover_xcheck.json
- sf_structure_check.json
- extra_checks.json
- snapshot.tar.gz
- laud_run.sh
- OWN.md
