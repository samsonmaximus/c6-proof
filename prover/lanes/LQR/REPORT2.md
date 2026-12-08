> **Lead notes (28 Nov 2026, 08:41 UTC).** The report below is the lane's text, unchanged.
>
> - **Status: certified by the lane, unrefereed** (except the two #10 split halves, ref1 by REF_32). A blind referee (REF_33) on `RPROOF2.md` is due and takes the next free slot; the machine is at load 7 with three lanes.
> - **Lead check, independent of the lane's verifier:** REF_29's verifier + CaDiCaL + drat-trim on all 20 certificates of the four covers that REF_32 had not seen: every cut and image accepted, every header equal to the lane's, all UNSAT + VERIFIED (five of #8 through the empty clause of one accepted cut).
> - **Lead's sampled cover test** (own stabiliser code, 621 matrices per support): no uncovered matrix for #4, #10, #8, #19. Float, sampled: evidence.
> - **If the referee confirms, class (a) of Q′ is complete.**
> - **The device** (any hand tree may be run inside any region) is the reason four supports fell in two hours after resisting growth for many hours. It has not been tried on the named open class (b) patterns; the lane is restarted on those.

# L-QR round 2 final report: the supports #19, #10, #4 (residual list) and #8 (N2 group)

**K(S) is Certified by the lane for all four targets: #19, #10, #4 and #8. Nothing is refereed yet.** With round 1 (27 residual supports and 20 of the N2 group, ref1 by REF_32) every one of the 30 residual class (a) supports and of the 21 N2 supports now has a certificate set; the round-2 part needs a referee before it is counted.

Proof document: `prover/lanes/LQR/RPROOF2.md` (md5 5291c4ab50868217812a5d89265697fc). `RPROOF.md` is untouched (md5 aa1c6474382ddd3379d29aaaffb479e0).

## 1. Statement

**K(S):** for every N there is no covering RF family of balanced words [N] → [6] with a pair (u,v) such that, after one colour permutation (and possibly exchanging u and v), supp D_uv = S exactly and (u,v) is of minimum agreement among the non-sc pairs of the family.

- **Certified (lane, unrefereed):** K(#19), K(#10), K(#4), K(#8).
- **Open:** none of the four.

## 2. What closed them

One observation, no new machinery: **the tree and the region are independent.** Theorem 3.2 of `LQD/DPROOF.md` is about an instance (S, hypotheses, nodes) and asks nothing that ties the nodes to the hypotheses: the hypotheses restrict D_uv, and every word of every tree exists in a covering family. So the region H_diag(d,c2) (the two largest diagonal cells are (d,d), (c2,c2)) may be refuted with any hand tree T(a,b), not only with T(d,c2) or T(c2,d), which is all round 1 tried. `rscanreg.py` runs the hand trees T(a,b) under H_diag(d,c2) and stops at the first INFEASIBLE one. Every region that was open closed this way with a plain hand tree (8 nodes), except the one region of #19 that I had already closed by the split of your item 1 before trying the scan.

| support | region that was open | closed by | engine time |
|---|---|---|---|
| #19 | {1,2} | T(1,5) under H_diag(1,2) | 13 s |
| #19 | {3,5} {4,5} | split D(0,1) ≤ D(1,1): T(5,3); D(1,1) ≤ D(0,1): T(5,3) + 78 grown nodes | 97 s; 1,121 s + 933 s (two invocations with checkpoint; 86 nodes, 69,761 cuts) |
| #10 | {0,1} | T(0,3) under H_diag(0,1) | 40 s |
| #10 | {3,5} {4,5} | T(3,4) under H_diag(3,5) | 6 s |
| #4 | {3,4} {3,5} {4,5} | T(1,5) under H_diag(3,4) | 49 s |
| #4 | {1,2} | T(1,3) under H_diag(1,2) | 960 s (cap 1,000 s) |
| #8 | {4,5} | T(4,2) under H_diag(4,5) | 27 s |

## 3. Certificates of record (all in `LQR/certs/`; md5 of the uncompressed content)

Every row: instance legal, CNF rebuilt from the definitions, every stored cut and every image under every instance automorphism re-derived from integer multipliers by `rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6, unchanged since round 1), CaDiCaL `s UNSATISFIABLE`, drat-trim `s VERIFIED`, header = clause count of the file; or one verified cut with an empty clause.

### #19  `.11..1/111.../1.1.../...11./...11./1....1`  — K(S) **Certified**

| region | instance | certificate | md5 | stored cuts / automorphisms / verified | CNF header = file | CaDiCaL / drat-trim | origin |
|---|---|---|---|---|---|---|---|
| {1,2} | T(1,5) | `r19_reg12_T15.json` | `f400da3b5309b84d2be56441a8882aa3` | 519 / 2 / 1038 | `p cnf 3320 30425` = 30425 | UNSATISFIABLE / VERIFIED | round 2 |
| {1,3} {1,4} {2,3} {2,4} | T(3,1) | `r19_diag_31_hand.json.gz` | `ff5543ab56bc040d753bef254a2e07e8` | 3595 / 1 / 3595 | `p cnf 3841 36172` = 36172 | UNSATISFIABLE / VERIFIED | round 1, not refereed |
| {1,5} {2,5} | T(1,5) | `r19_diag_15_hand.json.gz` | `dc02b09600dc58854801b59036238cf4` | 826 / 2 / 1652 | `p cnf 3360 31265` = 31265 | UNSATISFIABLE / VERIFIED | round 1, not refereed |
| {3,4} | T(3,4) | `r19_diag_34_hand.json.gz` | `5a53a2376707341d1452f7808d7d0524` | 291 / 2 / 582 | `p cnf 3096 28665` = 28665 | UNSATISFIABLE / VERIFIED | round 1, not refereed |
| {3,5} {4,5}, half 01 ≤ 11 | T(5,3) | `r19_diag_grow_53_out_01le11.json.gz` | `f565a57d99594f50b4fc71c23e645158` | 3968 / 1 / 3968 | `p cnf 3825 36449` = 36449 | UNSATISFIABLE / VERIFIED | round 2 |
| {3,5} {4,5}, half 11 ≤ 01 | T(5,3) + 78 grown nodes | `r19_diag_grow_53_out_11le01.json.gz` | `6f9f711f658e517901d5c72c352154b2` | 69761 / 1 / 69761 | `p cnf 49197 500678` = 500678 | UNSATISFIABLE / VERIFIED | round 2 |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{3,1}, π = 012435; {2,3} = π{3,1}, π = 021345 with u ↔ v; {2,4} = π{3,1}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021345 with u ↔ v; {4,5} = π{5,3}, π = 012435.

### #10  `111.../111.../11...1/...11./...11./..1..1`  — K(S) **Certified**

| region | instance | certificate | md5 | stored cuts / automorphisms / verified | CNF header = file | CaDiCaL / drat-trim | origin |
|---|---|---|---|---|---|---|---|
| {0,1} | T(0,3) | `r10_reg01_T03.json` | `bda99143302e0de1cfb73c51c0578b1d` | 1416 / 2 / 2832 | `p cnf 3788 34978` = 34978 | UNSATISFIABLE / VERIFIED | round 2 |
| {0,3} {0,4} {1,3} {1,4} | T(0,3) | `r10_diag_03_hand.json.gz` | `83a486ce3bef907c5808229cba25ddf1` | 1983 / 2 / 3966 | `p cnf 3956 37048` = 37048 | UNSATISFIABLE / VERIFIED | round 1, not refereed |
| {0,5} {1,5}, half 34 ≤ 33 | T(5,0) | `r10_diag_grow_50_out_34le33.json.gz` | `f57228008ca4ac59f2233584f6856534` | 1897 / 1 / 1897 | `p cnf 3538 32632` = 32632 | UNSATISFIABLE / VERIFIED | round 1, ref1 (REF_32) |
| {0,5} {1,5}, half 33 ≤ 34 | T(5,0) + 68 grown nodes | `r10_diag_grow_50_out_33le34.json.gz` | `da84e9bad0a06d626a2cdb739a6b7381` | 62852 / 1 / 62852 | `p cnf 41485 431293` = 431293 | UNSATISFIABLE / VERIFIED | round 1, ref1 (REF_32) |
| {3,4} | T(3,4) | `r10_diag_34_hand.json.gz` | `a53e28b264c82f55336509aedbe7cbfb` | 220 / 4 / 880 | `p cnf 3138 29034` = 29034 | UNSATISFIABLE / VERIFIED | round 1, not refereed |
| {3,5} {4,5} | T(3,4) | `r10_reg35_T34.json` | `f0fbf20ec210e44b148e1855230cb30d` | 207 / 4 / 828 | `p cnf 3204 29383` = 29383 | UNSATISFIABLE / VERIFIED | round 2 |

Symmetries used (π written as the string π(0)…π(5)): {0,4} = π{0,3}, π = 012435; {1,3} = π{0,3}, π = 102345; {1,4} = π{0,3}, π = 102435; {1,5} = π{5,0}, π = 102345; {4,5} = π{3,5}, π = 012435.

### #4  `...111/.11.../.11.../1..1../1...1./1....1`  — K(S) **Certified**

| region | instance | certificate | md5 | stored cuts / automorphisms / verified | CNF header = file | CaDiCaL / drat-trim | origin |
|---|---|---|---|---|---|---|---|
| {1,2} | T(1,3) | `r4_reg12_T13.json.gz` | `42b15a06e99e3c008de29c2b2da5e5da` | 4270 / 4 / 17080 | `p cnf 3772 48665` = 48665 | UNSATISFIABLE / VERIFIED | round 2 |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | T(1,3) | `r4_diag_13_hand.json.gz` | `f91edf10ee73c2f6181799ead494dff2` | 1968 / 4 / 7872 | `p cnf 3726 39125` = 39125 | UNSATISFIABLE / VERIFIED | round 1, not refereed |
| {3,4} {3,5} {4,5} | T(1,5) | `r4_reg34_T15.json` | `e8edb6a777d846367ba509421206d400` | 1569 / 4 / 6276 | `p cnf 3714 37681` = 37681 | UNSATISFIABLE / VERIFIED | round 2 |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435; {2,5} = π{1,3}, π = 021534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #8 (N2 group)  `11..1./1.11../.11.../.1.1../1...1./.....1`  — K(S) **Certified**

| region | instance | certificate | md5 | stored cuts / automorphisms / verified | CNF header = file | CaDiCaL / drat-trim | origin |
|---|---|---|---|---|---|---|---|
| {0,2} {0,3} | T(0,2) | `r8_diag_02_hand.json` | `650c4da854041feab4f89c40be20579b` | 20 / 2 / 40 | — | one verified cut with empty clause | round 1, not refereed |
| {0,4} | T(0,4) | `r8_diag_04_hand.json` | `f90d5940d1022839b61b09494abf0651` | 20 / 4 / 80 | — | one verified cut with empty clause | round 1, not refereed |
| {0,5} | T(0,5) | `r8_diag_05_hand.json` | `7928a49f39c1d22644768f6f23f2d20d` | 20 / 4 / 80 | — | one verified cut with empty clause | round 1, not refereed |
| {2,3} | T(2,3) | `r8_diag_23_hand.json` | `6eb33b87fd6752d349eaa97752902cc2` | 20 / 2 / 40 | — | one verified cut with empty clause | round 1, not refereed |
| {2,4} {3,4} | T(2,4) | `r8_diag_24_hand.json` | `6d94b622e1b29013edf86868a96baaed` | 20 / 2 / 40 | — | one verified cut with empty clause | round 1, not refereed |
| {2,5} {3,5} | T(2,5) | `r8_diag_25_hand.json.gz` | `c560bbd4981259cb8269bec7be88ecc2` | 468 / 2 / 936 | `p cnf 2768 26824` = 26824 | UNSATISFIABLE / VERIFIED | round 1, not refereed |
| {4,5} | T(4,2) | `r8_reg45_T42.json` | `ef61b06301f75642c67e2cff81ae8a41` | 1379 / 2 / 2758 | `p cnf 3474 32691` = 32691 | UNSATISFIABLE / VERIFIED | round 2 |

Symmetries used (π written as the string π(0)…π(5)): {0,3} = π{0,2}, π = 013245; {3,4} = π{2,4}, π = 013245; {3,5} = π{2,5}, π = 013245.

Count: 22 certificates of record in the four covers (17 UNSAT + 5 empty-clause); 12 round 1, not refereed, 2 round 1, ref1 (REF_32), 8 round 2.

Extra, not part of a cover: `r19_reg12_T25.json` (region {1,2} of #19 by T(2,5), `p cnf 3248 30057`, verified).

## 4. The cover, re-derived from the certificates alone

`rcover2.py` reads only the certified certificate files (hypotheses from the file), computes H_diag(x,y) for every unordered pair {x,y} of diagonal colours, enumerates all (π, swap) with image of S equal to S, and looks for one certificate whose mapped hypotheses all lie in H_diag(x,y), or two whose mapped hypotheses are subsets of H_diag(x,y) plus h ≥ 0 and plus −h ≥ 0. Result: #19: 10 of 10 pairs covered; #10: 10 of 10 pairs covered; #4: 10 of 10 pairs covered; #8: 10 of 10 pairs covered. The table with π for every pair is §4c of `RPROOF2.md`.

## 5. What is open, and what a referee should look at

- **Open: none of the four.**
- The one new argument is the independence of tree and region (§2). It is a reading of Theorem 3.2 of `DPROOF.md`, not a new lemma, but all eight round-2 certificates rest on it.
- Twelve certificates in the covers were produced in round 1 for regions of the then open supports (3 for #19, 2 for #10, 1 for #4, 6 for #8; five of the #8 ones are empty-clause certificates of regions that contain no D at all). They were on file but not in the tables of `RPROOF.md`, so REF_32 did not see them. Verified by `rverify.py` in round 2.
- The two #10 split certificates were re-certified by REF_32 in round 1.

## 6. Validation (Evidence; N between 30 and 144; nothing here is a statement for all N)

- **Word level at random hypothesis-satisfying D** (`rval.py`, own encoder with actual words): 15 certificates, 149 instances, N = 30 to 96: 149 UNSAT, 0 SAT.
- **Word level at the feasible D of the tree that failed** (`rgrowwl.py cert=`): in 6 formerly open regions, at an integer version of the LP solution of a tree that stayed FEASIBLE there (N = 144, 72, 96, 72, 66, 90): that tree is SAT at word level in 6 of 6 cases (models brute-force checked), and the certified tree of the same region is UNSAT at the same D in 6 of 6. So the old tree really has words at that D and the new one has none.
- **Grown certificates** (`rgrowval.py`): `r19_diag_grow_53_out_11le01.json` (86 nodes) at N = 54: base tree UNSAT, grown tree UNSAT; `r10_diag_grow_50_out_33le34.json` (76 nodes) at N = 42: base tree SAT, grown tree UNSAT. (D = a feasible LP point of the base tree in the same region and half; for #19 that point has no words at N = 54 even for the base tree.)
- **Kill test of the device** (`rkill2.py`): split family F_B (covering, RF), random pairs, region = two largest diagonal cells, every hand tree T(a,b) under H_diag of the region: 19 pairs (N = 30, 36, 48), 380 instances: FEASIBLE 380; INFEASIBLE 0 (an INFEASIBLE answer would be a soundness bug).
- **Second verifier** (L-QD's `dqverify.py`, no code shared with `rverify.py`): 20 certificates submitted, 20 accepted (UNSAT + drat-trim VERIFIED): `r10_diag_03_hand.json.gz`, `r10_diag_34_hand.json.gz`, `r10_reg01_T03.json`, `r10_reg35_T34.json`, `r19_diag_15_hand.json.gz`, `r19_diag_31_hand.json.gz`, `r19_diag_34_hand.json.gz`, `r19_diag_grow_53_out_01le11.json.gz`, `r19_diag_grow_53_out_11le01.json.gz`, `r19_reg12_T15.json`, `r4_diag_13_hand.json.gz`, `r4_reg12_T13.json.gz`, `r4_reg34_T15.json`, `r8_diag_02_hand.json`, `r8_diag_04_hand.json`, `r8_diag_05_hand.json`, `r8_diag_23_hand.json`, `r8_diag_24_hand.json`, `r8_diag_25_hand.json.gz`, `r8_reg45_T42.json`.

## 7. Feasible answers recorded (engine answers about one tree in one region, not statements about families)

Full table: `RPROOF2.md` §5 (D in units of λ, active conditional nodes, defect = mass of D outside the best sc mask, of 6 λ).

- Round-1 trees T(d,c2), T(c2,d) in their own region: no conditional node active and defect 0.12 to 0.33 λ in #19 {3,5}, #10 {0,5}, #10 {3,5}; conditional nodes active and defect 0.42 to 0.93 λ in #19 {1,2}, #10 {0,1}, #4 {1,2}, #4 {3,4}, #8 {4,5}. The defect number does not separate "near-sc" from "another kind" sharply (other scan trees are FEASIBLE with six active nodes at defect 0.14 to 0.18 λ), so I report the numbers and make no claim about kinds.
- What you asked for a feasible D "of another kind": at an integer version of that D the failing tree does have words (six regions tested, N = 66 to 144, all SAT and brute-force checked). So for those trees the design was wrong at that D; the cap was not the problem. The fix was the first word.
- UNKNOWN answers of the scans (cap 50 to 150 s per tree) are undecided and nothing more.

## 8. Not done, trade-offs, process notes

- Not run because they became unnecessary: growth in region {1,2} of #19, the S3 design and the split on D(1,2) for #4, growth for #8, off-diagonal first words, the RG / L2g designs, L-QT's triangle-rule engine. No certificate of this report uses L-QT's rule.
- One certificate per region; I did not look for smaller or split-free alternatives (#19 {3,5} keeps its split with an 86-node half, `p cnf 49197 500678`, 20.3 MB as .json.gz).
- One engine or solver process at a time through a queue. The assembly of the documents and the cover check ran as a second Python process; each run decompresses the two large certificates and takes one to three minutes of one core, several times while a queue job was running. The queue daemon reached the 2-hour limit of its shell at 08:31 UTC and was stopped by the harness in the middle of the last job (second-verifier run on the largest certificate); I re-ran that one job alone and it finished.
- A bug in my resume loop (`runres2.sh` looked for the word UNKNOWN anywhere in the output, and the history of a finished run contains it) started a useless third invocation of the #19 growth run after its certificate was already exported; I killed it after about 25 minutes. The certificate of record is the one from the second invocation and is the one verified. Fixed.
- `rgrow.py`: on resume, the reload of saved cuts now counts against the budget of the invocation.
- `RPROOF.md` was not edited. `rfinal.py` no longer writes to it.

## 9. Files (all under `prover/lanes/LQR/`)

- `RPROOF2.md`: statement, device, tables per region (hypotheses, instance, certificate, md5, cuts, header, CNF md5, verdicts), symmetries, cover check for every pair, feasible data, validation, node lists of grown instances. Assembled by `rfinal2.py` from `RPROOF2_head.md`, `RPROOF2_open.md`, `RPROOF2_tail.md` and the certificate files and logs.
- New certificates: `certs/r19_reg12_T15.json`, `certs/r19_reg12_T25.json` (extra), `certs/r19_diag_grow_53_out_01le11.json.gz`, `certs/r19_diag_grow_53_out_11le01.json.gz`, `certs/r10_reg01_T03.json`, `certs/r10_reg35_T34.json`, `certs/r4_reg34_T15.json`, `certs/r4_reg12_T13.json.gz`, `certs/r8_reg45_T42.json`. No stored file is above 21 MB.
- New scripts: `rscanreg.py` (scan of hand trees in a region), `rreg2.py`, `rcover2.py` (cover from certificates alone), `rkill2.py`, `rgrowwl.py`, `rprobe2.py`, `rprobeq.py`, `rvalq2.sh`, `rxwlq.sh`, `rxv.sh`, `rq2.sh`, `qadd.py`, `rfinal2.py`, `rreport2.py`; changed: `rgrow.py`, `rgrowsum.py` (option `reg=a,b`), `runres2.sh`, `rvq.py` (option `force`), `rstatus.py`, `rreport.py`, `rfinal.py`.
- Logs: `logs/` (copies of the scratch logs: `round2.jsonl`, `scanreg.jsonl`, `rv.jsonl`, `grow.jsonl`, `growx.jsonl`, `rval.jsonl`, `rgrowval.jsonl`, `rgrowwl.jsonl`, `rkill2.jsonl`, `probe2.jsonl`, `cover2.jsonl`, `xv.log`, `queue2.log`).
