# L-AUD: audit of the class (b) accounting (own notes)

Started 28 Nov 2026, 21:41 UTC. Scratch: /tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/laud

## Snapshot
- Cube files and certification records: copied 21:41:22-21:41:23 UTC (`snap/SNAPSHOT_TIME.txt`). 201 files cubes_*.jsonl, 10,706 lines in all;
  results_cert.jsonl 219 lines (md5 33f5ef59cc95af2c32bff3f7956a10b4); cubes_s8 141 lines, cubes_rg3 2, cubes_unk2 14.
  round3.py (pid 510) and cover.py s8 were running at that time.
- Named-closure lists (LQT, LEAD_PM, LQC residue files, referee record files): copied 21:43 UTC. LQT/ns_reg_closed.json and sf_closed.json
  had mtime 21:39, so lane L-QT was writing too.
- classb_all.bin md5 b00846a86b4fd8bd8918797ff6d68f28 (same as in REF_34).

## Task 1 (census), done 21:46
- laud_enum.c: all 2^30 off-diagonal sets, is-minimum test under the 1440 maps, then every orbit representative classified from
  the definitions (union of contained permutation matrices = S; 20 sc masks; cycle type (6)/(3,3); strong components).
- 778,084 orbit representatives (orbit sizes sum to 2^30; 778,084 = (1,540,944 + 15,224)/2, digraphs on 6 points up to isomorphism and reversal).
- 532,584 with total support, 28 of them sc, class (b) 532,556 = 85,157 + 444,498 + 2,778 + 61 + 61 + 1.
- Output file byte-identical to LQC/classb_all.bin (mask, shape, forcing flag, stabiliser order, order of the records). 44 s.

## Task 2 (cube table)
- laud_cubes.py: 10,706 cube lines (10,605 distinct (pos, neg)); status R34 4,580 / R38 1,669 / certified unrefereed 4,367 / no certified batch 90.
- 219 certification records: 37 matched by REF_34 records (md5 equal, UNSAT, VERIFIED), 32 by REF_38, 149 certified without referee
  record, 1 not certified (six2 0..231, SATISFIABLE, superseded by six2 0..249 after 18 stale cubes were discarded).
- Checks passed for all 218 certified records: number of cubes from the CNF header, clause checksum
  (file clauses = base + cut clauses + 1 + cube literals of the snapshot cubes), cube nlog <= certificate nlog.
- The referees' own copies of the cube files (REF_34/snap, REF_38/pools, REF_38/snap) agree cube by cube with the snapshot on all 69 refereed batches.
- The 90 cubes outside certified batches: s7 0..59 (60; copies of s6 0..59?), ab20 2686, s8 130..140 (11), six2_discarded_stale (18).

## Task 2 (cover), done 21:47
- laud_cover.c (own method: one bitset over the classes per cell, AND over the literals of each of the distinct images of a cube):
  10,706 cubes, 15,089,550 distinct images, 52,602,685 (class, cube) pairs; 43 CPU-s.
- laud_cover_table.py: in a cube refereed by REF_34 521,100; in a refereed cube (REF_34 or REF_38) 526,441; in a cube of a certified
  batch 532,122; only in unrefereed certified cubes 5,681; only in uncertified cubes 19 (all s8 130..140); in no cube 415.
- Certified depth-2 cubes cover 37,003 classes, class by class equal to LQC/covered_d2_certified.bin (19:41 UTC). LQC/covered_any_depth.bin
  (527,604) and covered_certified.bin (526,693) are subsets of my certified set: they do not contain the PC runs.
- laud_cover_xcheck.py (second method, other side of the definition: all 1440 images of every canonical support tested against
  the cube itself, numpy): 96 cubes (40 random, all of unk2, rg3, rgl, s8 110.., ab20 2140 and 2686), 350,902 class matches, 0 differences.

## Task 3 (named closures), done 22:00
- laud_certindex.py: field S of 6,356 certificate files (LQD/certs, LQR/certs, LQT/certs, LQT/certs_sf, LEAD_PM/aw_sweep/certs, REF_36/certs,
  REF_37/certs) mapped to classes with own canonical form. All 5,582 files named c<class>_* have S identical to the canonical mask
  of that class; all 109 LQR files b<100000+class>_* have S in that class.
- Referee records are matched by md5 of the file content: REF_29/out/recert.jsonl, REF_35/ver.jsonl, REF_36/out/recert.jsonl,
  REF_37/out/recert.jsonl, REF_41/r41_verify_all.jsonl and r41_verify_t7.jsonl.
- laud_named.py: 434 classes outside certified cubes = 94 rows of the lead's consolidated list + 309 new survivors + 31 undecided.
  No class outside the certified cubes is missing from the lead's lists. No closure with a support mismatch, a missing file or
  an md5 different from the list.
- FOUND: class 47637 (shape {2,2,2}, the matching support, = sample support 0 of LQD/classb_sample200.json) is carried as "undecided" /
  OPEN by the lead and by L-QT (sf_open_new.json), but lane L-QD has the hypothesis-free certificate LQD/certs/t3_c21_00_11.json for
  exactly this support (md5 412ed79c832c406d9890234ad482d045), re-certified by REF_29 ("Matching support 2+2+2: ref1").
- Stale statuses in the lead's consolidated list: classes 10, 62, 63, 64, 80, 81, 129 are labelled "unrefereed"; their files have REF_37 records
  (REF_37 report: 75 closures, 150 files; sample support 8).
- sf_closed.json (mtime 21:39) has 14 classes: the 13 of REF_41 and 47651, which sf_open_new.json (21:27) still lists as OPEN.
- sf_new.jsonl (21:35) has later AW+AVG records for 52146 and 53192 (12 files each, on disk, structure ok); both are still in sf_open_new.json
  and not in sf_closed_new.json.
- laud_sfcheck.py: structure of the 346 + 2 round-6 sample-family closures (S cell for cell, only order hypotheses that are S-preserving
  transpositions and t-bounds, six AW cases with the exact AW row, t-ranges meet, pair/AVG parts complete): 348 of 348 without issue.
  No cut re-derived, no solver run.

## Task 4 (cross-checks), laud_extra.py
- The referee queue REF_38/ver/todo3.jsonl (21:41) lists exactly the 149 certified batches without referee record, with equal md5.
- The 133 PC certification records equal the merged records (md5, header).
- Live engine verdicts (LQC/state_*, read at 22:00, not part of the snapshot): 910 classes FEASIBLE at depth 1 in some run, none in a certified
  depth-1 cube; of the 434 classes outside certified cubes 433 are FEASIBLE at depth 1 and one (47637) is UNKNOWN.
- Other sessions were writing at the same time: round3.py / cover.py s8 (LQC), lane L-QT, REF_38 (third queue), REF_42, REF_43.

## Regeneration
- sh laud_run.sh SCRATCH  (unpacks snapshot.tar.gz, compiles, runs everything; about 25 min with the sampled second cover method).
- Regeneration test 22:03-22:08 UTC in a fresh scratch directory (without the sampled second cover method): master_summary.json,
  open_classes.json, unrefereed.json, named_closures.json, sf_structure_check.json, cover_counts.json, cube_table.json, extra_checks.json
  and master_table.csv.gz identical to the first run.

## Result (snapshot 21:41-21:43 UTC)
- 532,556 classes; 526,441 in a refereed cube; 5,681 only in unrefereed certified cubes; 434 in no certified cube.
- Of the 434: 80 with a named finite closure whose files all have a referee record (REF_37 69, REF_35 7, REF_29 3, REF_36 1),
  2 with an unrefereed named finite closure (8493, 8494), 352 with no closure for finite families.
- The 352: all have a sample-family certificate set with matching supports; 13 with REF_41's class-level verdict, 70 with the lead's
  average-word files re-verified by REF_41, 269 unrefereed. None without any closure.
- Files: master_summary.json (counts), open_classes.json (the 352), unrefereed.json, named_closures.json (every closure with its files),
  master_table.csv.gz (one line per class), cube_table.json (every cube and batch with status), cover_counts.json, cover_xcheck.json,
  sf_structure_check.json, extra_checks.json, snapshot.tar.gz.

## Not checked
- No certificate was re-verified (no cut re-derived, no solver run): referee status rests on the referees' record files, matched by md5.
- Completeness of region covers and of case splits (L-QR classes, Theorem 12.5 classes, 8493, 8494, sf_closed.json) beyond the simple
  t-range and six-case checks of laud_sfcheck.py; conformity of C1/C2 pairs with Proposition 12.2; the averaging rows.
- The mathematics (CPROOF, DPROOF, TPROOF, RPROOF, NOTE7-9, BRIDGE).
- Anything written after the snapshot (s8 130.., later L-QT tables, REF_38's third queue, REF_42, REF_43).
- That class (b) is the right set (classes (a) and other parts of Q' are outside this audit).
