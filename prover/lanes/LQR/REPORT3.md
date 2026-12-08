> **Lead notes (28 Nov 2026, 11:05 UTC).** The report below is the lane's text, unchanged.
>
> - **Status: certified by the lane, unrefereed.** Blind referee REF_35 is launched on `RPROOF3.md`.
> - **Results:** sample support 55 and J3+J3+(0,3),(3,0) are excluded for all N; so are nine {4,1,1} classes of L-QC's depth-1 residue (1, 2, 3, 11, 12, 17, 19, 23, 53). The 4-leaf star with centre resists every tree of every family tried, and the failing trees are realised by explicit words.
> - **Lead checks, independent of the lane's verifier:** REF_29's verifier + CaDiCaL + drat-trim on the eight non-empty certificates of record for supports 55 and J3+J3 (all accepted, headers equal, UNSAT, VERIFIED; done on the interim report); sampled cover test, 751 matrices per support, none uncovered. The certificates of the nine {4,1,1} classes were not checked by the lead.
> - **Reading of the table in section 4:** "Open" for class 0 (3-leaf star with centre) and class 2839 (5-leaf star with centre) means "not closed by this lane's scan". Both are excluded by refereed certificates of L-QD (S3c and S5c, REF_29). Only the 4-leaf star with centre (class 61) is open among the stars.
> - **The new tree types** (conditional words on the rows where the first word keeps the colour it has just used, or a pinned colour) are the thing for the referee to attack first.

# L-QR round 3 final report: the region scan on class (b)

**Targets 1 and 2 are closed: K(S) is Certified by the lane for sample support 55 and for J3+J3+(0,3),(3,0). Target 3, the 4-leaf star with centre, stays Open: every tree tried is FEASIBLE and the failing trees have actual words at their feasible D. Target 4: 9 of the 11 {4,1,1} classes are Certified (1, 2, 3, 11, 12, 17, 19, 23, 53); class 10 and the three stars with centre are open; the 19 {4,2} classes were scanned only in part (7 regions of 2 classes, all still open) and none closed. Nothing is refereed.**

What closed the supports is not the scan of hand trees but a smaller tree whose conditional words sit on rows the hand tree leaves out (§2). That tree type is new and is the first thing a referee should look at.

## 1. Statement

**K(S):** for every N there is no covering RF family of balanced words [N] → [6] with a pair (u,v) such that, after one colour permutation (and possibly exchanging u and v), supp D_uv = S exactly and (u,v) is of minimum agreement among the non-sc pairs of the family. **K(S | H)** is the same with D_uv restricted by the linear hypotheses H; it is what one certified instance with hypotheses proves.

## 2. What did it

The plain scan you asked for (every hand tree T(a,c) inside every region) closed one region only (J3+J3, region {0,3}, by T(1,2)). It was run on the three named supports (complete on the star, 25 s per tree on two regions of support 55, on region {0,3} of J3+J3) and not on target 4. What closed the rest is a change in where the conditional words sit.

- The hand tree T(a,c) has first word p covering an (a,a)-row in colour c, and 12 conditional words on the rows of A_g for g outside {a,c}.
- **T^c(a,c)**: the same first word, with the conditional words on the rows of A_c instead: "IF p has colour c on a row where u = v = c, some word covers one such row in colour c3", for the five c3 ≠ c. 7 nodes.
- **T^{ac}(a,c)**: the same for g ∈ {a,c}; 12 nodes. **T^pin(a,c)**: the same for g = a pinned colour; 7 nodes with one pinned colour.
- On the {4,1,1} classes (pinned colours 4 and 5) one tree does all the work: **T^{ac}(4,5)**, where p covers a row of the pinned class A_4 in the other pinned colour 5 and the conditional words sit on A_4 and A_5.
- These are ordinary conditional coverage nodes (trigger = a (u,v,p)-type that is not the requirement type of p). Same engine, same cut rule, `rverify.py` unchanged.
- Cover: the two largest diagonal cells among the **active** colours (pinned colours left out), one certified instance per orbit of pairs under Stab(S). For a support without pinned colours this is the cover of rounds 1 and 2.

Two facts worth keeping, both Evidence:

- **L1 inside a region is fast and sometimes decisive.** L1 (every first word in one instance, no conditional words) answers in about 1 s on the supports with pinned colours. It is FEASIBLE in the non-empty regions of support 55 and of the star, and INFEASIBLE in 9 regions of the {4,1,1} classes.
- **L2g inside a region did not finish**: 423 nodes, UNKNOWN at 300 s in two regions of support 55 that a 7-node tree then closed in 13 s and 58 s. A model of L2g restricts to a model of every T(a,c), so L2g FEASIBLE would have answered the whole hand-tree scan of a region at once; it never got there.

Proof document: `prover/lanes/LQR/RPROOF3.md` (md5 3e74aed51a1b0e3c1f8c9b8b55b96685). `RPROOF.md` (md5 aa1c6474382ddd3379d29aaaffb479e0) and `RPROOF2.md` (md5 5291c4ab50868217812a5d89265697fc) are untouched.

## 3. Certificates of record for the named supports (all in `LQR/certs/`; md5 of the uncompressed content)

Every row: instance legal, CNF rebuilt from the definitions, every stored cut and every image under every instance automorphism re-derived from integer multipliers by `rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6, unchanged since round 1), CaDiCaL `s UNSATISFIABLE`, drat-trim `s VERIFIED`, header = clause count of the file; or one verified cut with an empty clause. The cuts column is stored cuts / automorphisms / cuts verified.

**1055 sample 55 `11.11./111.../.11.../1..1../1...1./.....1`: K(S) Certified**

| region | instance | nodes | certificate | md5 | cuts | CNF header = file | verdict | engine s |
|---|---|---|---|---|---|---|---|---|
| {0,1} | T(0,1) | 14 | `b1055_act01_00c1.json` | 1a0902109cb031d4944d9b1db2930585 | 21 / 4 / 84 | — | empty clause (region has no D or dies by one cut) | 0 |
| {0,2} | T(0,1) | 14 | `b1055_act02_00c1.json` | e81c7ca464ffcc9387cc18a76784db51 | 21 / 4 / 84 | — | empty clause (region has no D or dies by one cut) | 0 |
| {0,3} {0,4} | T(0,1) | 14 | `b1055_act03_00c1.json` | f090f878c6866d8804397f1c9a94da6f | 21 / 2 / 42 | — | empty clause (region has no D or dies by one cut) | 0 |
| {1,2} | T^c(3,5) | 7 | `b1055_act12_33c5g5.json` | a9f78dc2ae5beb4bd59dd3f2e2699bcd | 310 / 2 / 620 | p cnf 2277 21984 = 21984 | UNSATISFIABLE / VERIFIED | 13 |
| {1,3} {1,4} | T(0,1) | 14 | `b1055_act13_00c1.json` | 0cf50787eefaa9a677af02ab6104c29c | 21 / 2 / 42 | — | empty clause (region has no D or dies by one cut) | 0 |
| {2,3} {2,4} | T^pin(4,2) [words on A_g, g ∈ {5}] | 7 | `b1055_act23_44c2g5.json` | 8b92a45e19b0b40241eeaa983c1fe83a | 1221 / 2 / 2442 | p cnf 3025 28200 = 28200 | UNSATISFIABLE / VERIFIED | 58 |
| {3,4} | T^pin(2,3) [words on A_g, g ∈ {5}] | 7 | `b1055_act34_22c3g5.json` | 3fe501b6698536f8445c1aa172a7e885 | 1907 / 2 / 3814 | p cnf 3150 30272 = 30272 | UNSATISFIABLE / VERIFIED | 84 |

Cover from the certificate files alone (`rcover3.py`): 10 of 10 pairs of active colours covered; |Stab(S)| = 4.

**2001 J3+J3+(0,3),(3,0) `1111../111.../111.../1..111/...111/...111`: K(S) Certified**

| region | instance | nodes | certificate | md5 | cuts | CNF header = file | verdict | engine s |
|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} {3,4} {3,5} | T^c(4,1) | 7 | `b2001_act01_44c1g1.json` | 280d0732b4b2e8fa647c5f80197a9597 | 76 / 2 / 152 | p cnf 1757 18714 = 18714 | UNSATISFIABLE / VERIFIED | 2 |
| {0,3} | T^{ac}(1,4) | 12 | `b2001_act03_11c4g14.json` | 3eb7ca86e6ec2138081ef91ca641e5e4 | 101 / 2 / 202 | p cnf 2826 33486 = 33486 | UNSATISFIABLE / VERIFIED | 3 |
| {0,3} (second certificate) | T*(1,2) | 32 | `b2001_act03_11c2x.json` | 8b8005adc8dac2e8fc31d390fcb68b40 | 573 / 4 / 2292 | p cnf 15074 141880 = 141880 | UNSATISFIABLE / VERIFIED | 30 |
| {0,3} (second certificate) | T(1,2) | 14 | `b2001_act03_11c2.json` | f2b2d1f9895ebe3fb28ca5f0d137be0f | 197 / 4 / 788 | p cnf 5903 55705 = 55705 | UNSATISFIABLE / VERIFIED | 8 |
| {0,4} {0,5} {1,3} {2,3} | T^c(1,4) | 7 | `b2001_act04_11c4g4.json` | f4db0d43ff3fdbfc0b21b5de89daff8a | 85 / 2 / 170 | p cnf 1749 18677 = 18677 | UNSATISFIABLE / VERIFIED | 3 |
| {1,2} {4,5} | T^c(4,1) | 7 | `b2001_act12_44c1g1.json` | 3b9ac96f52ad4773a655b8c2bd9c249c | 237 / 2 / 474 | p cnf 2906 25912 = 25912 | UNSATISFIABLE / VERIFIED | 12 |
| {1,4} {1,5} {2,4} {2,5} | T^c(1,4) | 7 | `b2001_act14_11c4g4.json` | 151b1c45b7bbd9846ee2451bc6e533af | 193 / 2 / 386 | p cnf 2542 23642 = 23642 | UNSATISFIABLE / VERIFIED | 10 |

Cover from the certificate files alone (`rcover3.py`): 15 of 15 pairs of active colours covered; |Stab(S)| = 16.

**2004 4-leaf star with centre `11111./11..../1.1.../1..1../1...1./.....1`: K(S) Open (1 of 2 regions open)**

| region | instance | nodes | certificate | md5 | cuts | CNF header = file | verdict | engine s |
|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} {0,3} {0,4} | L1 (all 62 first words, no conditional words) | 63 | `b2004_act01_L1.json` | 71c058909c8f7dd9ae75d6d4dfa91ba7 | 1241 / 12 / 14892 | — | empty clause (region has no D or dies by one cut) | 1 |

## 4. Target 4: classes of L-QC's residue of shape {4,1,1}, {4,2} and the stars with centre (32 classes not killed by L-QC's sample)

| class | shape | regions | empty | closed by L1 in the region | closed by another tree | open | open ones scanned with single-first-word trees | K(S) |
|---|---|---|---|---|---|---|---|---|
| 0 | 411 | 2 | 1 | 0 | 0 | 1 | 1 | Open |
| 1 | 411 | 4 | 2 | 1 | 1 | 0 | 0 | **Certified** |
| 2 | 411 | 6 | 4 | 1 | 1 | 0 | 0 | **Certified** |
| 3 | 411 | 4 | 2 | 1 | 1 | 0 | 0 | **Certified** |
| 10 | 411 | 4 | 2 | 1 | 0 | 1 | 1 | Open |
| 11 | 411 | 4 | 1 | 1 | 2 | 0 | 0 | **Certified** |
| 12 | 411 | 6 | 3 | 1 | 2 | 0 | 0 | **Certified** |
| 17 | 411 | 3 | 2 | 0 | 0 | 1 | 0 | **Certified** (one hypothesis-free certificate: T°(2,3)) |
| 19 | 411 | 6 | 4 | 1 | 1 | 0 | 0 | **Certified** |
| 23 | 411 | 4 | 1 | 1 | 2 | 0 | 0 | **Certified** |
| 53 | 411 | 3 | 1 | 1 | 1 | 0 | 0 | **Certified** |
| 61 | 51 | 2 | 1 | 0 | 0 | 1 | 1 | Open |
| 2839 | 6 | 2 | 1 | 0 | 0 | 1 | 1 | Open |
| 2867 | 42 | 5 | 2 | 0 | 0 | 3 | 3 | Open |
| 5103 | 42 | 8 | 3 | 0 | 0 | 5 | 4 | Open |
| 5104 | 42 | 11 | 6 | 0 | 0 | 5 | 0 | Open |
| 5405 | 42 | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 8492 | 42 | 6 | 3 | 0 | 0 | 3 | 0 | Open |
| 8493 | 42 | 11 | 6 | 0 | 0 | 5 | 0 | Open |
| 8494 | 42 | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 47638 | 42 | 7 | 3 | 0 | 0 | 4 | 0 | Open |
| 47639 | 42 | 8 | 2 | 0 | 0 | 6 | 0 | Open |
| 47640 | 42 | 11 | 5 | 0 | 0 | 6 | 0 | Open |
| 47645 | 42 | 6 | 3 | 0 | 0 | 3 | 0 | Open |
| 47647 | 42 | 11 | 6 | 0 | 0 | 5 | 0 | Open |
| 47650 | 42 | 7 | 3 | 0 | 0 | 4 | 0 | Open |
| 49934 | 42 | 8 | 2 | 0 | 0 | 6 | 0 | Open |
| 54549 | 42 | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 55976 | 42 | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 55977 | 42 | 7 | 3 | 0 | 0 | 4 | 0 | Open |
| 55979 | 42 | 11 | 3 | 0 | 0 | 8 | 0 | Open |
| 250988 | 42 | 6 | 1 | 0 | 0 | 5 | 0 | Open |

**Fall to the scan: 9 of 32 classes** (1, 2, 3, 11, 12, 17, 19, 23, 53).

Non-trivial certificates of target 4 (all verified as above unless marked):

| class | region | instance | nodes | certificate | md5 | cuts | CNF header = file | verdict | engine s |
|---|---|---|---|---|---|---|---|---|---|
| 1 | {1,2} | L1 (all 50 first words, no conditional words) | 51 | `b100001_act12_L1.json` | 308c477fd921de4f23f1e5beae20f399 | 867 / 4 / 3468 | p cnf 9000 48455 = 48455 | UNSATISFIABLE / VERIFIED | 1 |
| 1 | {1,3} {2,3} | T^{ac}(4,5) | 12 | `b100001_act13_44c5g45.json` | d17913916259d00e00401e98a39b3fe8 | 265 / 1 / 265 | p cnf 2770 32696 = 32696 | UNSATISFIABLE / VERIFIED | 8 |
| 2 | {1,2} | L1 (all 54 first words, no conditional words) | 55 | `b100002_act12_L1.json` | b37581cbd66d9ec3b4ee6d57a0a929c2 | 1000 / 2 / 2000 | p cnf 10044 53025 = 53025 | UNSATISFIABLE / VERIFIED | 1 |
| 2 | {1,3} | T^{ac}(4,5) | 12 | `b100002_act13_44c5g45.json` | 5c540e3932f9965df551ecfae23b0351 | 449 / 1 / 449 | p cnf 3499 37230 = 37230 | UNSATISFIABLE / VERIFIED | 17 |
| 3 | {1,2} | L1 (all 58 first words, no conditional words) | 59 | `b100003_act12_L1.json` | fdfce1008ddc77d440dadd6e243d6058 | 1121 / 4 / 4484 | p cnf 11136 57707 = 57707 | UNSATISFIABLE / VERIFIED | 1 |
| 3 | {1,3} {2,3} | T^{ac}(4,5) | 12 | `b100003_act13_44c5g45.json` | fca47e22ed13e78c767a7c5db1360cbd | 404 / 1 / 404 | p cnf 3813 39045 = 39045 | UNSATISFIABLE / VERIFIED | 20 |
| 10 | {0,3} {1,2} | L1 (all 54 first words, no conditional words) | 55 | `b100010_act03_L1.json` | 29347b90f6e55696bfb3dad8559c67bf | 1063 / 4 / 4252 | p cnf 10044 51950 = 51950 | UNSATISFIABLE / VERIFIED | 2 |
| 11 | {0,3} | T^{ac}(4,5) | 12 | `b100011_act03_44c5g45.json` | 44fdecf9710efbe4e3266f3127073787 | 168 / 2 / 336 | p cnf 2892 33416 = 33416 | UNSATISFIABLE / VERIFIED | 6 |
| 11 | {1,2} | L1 (all 54 first words, no conditional words) | 55 | `b100011_act12_L1.json` | 1eba0d3ec02582773ccfd904ab685f63 | 992 / 4 / 3968 | p cnf 10044 53030 = 53030 | UNSATISFIABLE / VERIFIED | 1 |
| 11 | {1,3} {2,3} | T^{ac}(4,5) | 12 | `b100011_act13_44c5g45.json` | 46107bcc466a4b382c0916db957dd38a | 198 / 1 / 198 | p cnf 2686 32101 = 32101 | UNSATISFIABLE / VERIFIED | 6 |
| 12 | {0,3} | T^{ac}(4,5) | 12 | `b100012_act03_44c5g45.json` | 6eccb54a93a34989f5e9a70ea4fe1f07 | 227 / 1 / 227 | p cnf 2931 33576 = 33576 | UNSATISFIABLE / VERIFIED | 8 |
| 12 | {1,2} | L1 (all 58 first words, no conditional words) | 59 | `b100012_act12_L1.json` | d9f2d59dc95be2f75d7c4ac44a2c47dd | 1131 / 2 / 2262 | p cnf 11136 57704 = 57704 | UNSATISFIABLE / VERIFIED | 1 |
| 12 | {2,3} | T^{ac}(4,5) | 12 | `b100012_act23_44c5g45.json` | 4d6608dcd0be60c6a5ac7a1ba5c0183c | 358 / 1 / 358 | p cnf 3563 37499 = 37499 | UNSATISFIABLE / VERIFIED | 12 |
| 17 | all D (no hypothesis) | T°(2,3) | 4 | `b100017_free_22c3x0123.json` | a9ba31ca78794317ac140a11738c337e | 359 / 4 / 1436 | p cnf 1068 10807 = 10807 | UNSATISFIABLE / VERIFIED | 12 |
| 19 | {1,2} | L1 (all 58 first words, no conditional words) | 59 | `b100019_act12_L1.json` | 195b6d25f787f374f0602b5bcb4a439d | 1121 / 2 / 2242 | p cnf 11136 59080 = 59080 | UNSATISFIABLE / VERIFIED | 1 |
| 19 | {2,3} | T^{ac}(4,5) | 12 | `b100019_act23_44c5g45.json` | 0a1516e2f7741f09a318c58df9e0cda0 | 226 / 1 / 226 | p cnf 2912 33725 = 33725 | UNSATISFIABLE / VERIFIED | 7 |
| 23 | {0,3} | T^{ac}(4,5) | 12 | `b100023_act03_44c5g45.json` | 583e0c91710999ee301c3b7298d0f6f2 | 209 / 4 / 836 | p cnf 3345 36362 = 36362 | UNSATISFIABLE / VERIFIED | 9 |
| 23 | {1,2} | L1 (all 62 first words, no conditional words) | 63 | `b100023_act12_L1.json` | 62bed0edebba0312967cb60696b4bd6b | 1258 / 8 / 10064 | p cnf 12276 62492 = 62492 | UNSATISFIABLE / VERIFIED | 1 |
| 23 | {1,3} {2,3} | T^{ac}(4,5) | 12 | `b100023_act13_44c5g45.json` | 71e544cf1e54930b6e0ef26b760ab73e | 358 / 2 / 716 | p cnf 3980 40234 = 40234 | UNSATISFIABLE / VERIFIED | 17 |
| 53 | {0,2} {0,3} {1,2} {1,3} | L1 (all 70 first words, no conditional words) | 71 | `b100053_act02_L1.json` | eb4de6a94ee246a3059819e9c432825e | 1557 / 4 / 6228 | p cnf 14700 74032 = 74032 | UNSATISFIABLE / VERIFIED | 1 |
| 53 | {2,3} | T^{ac}(4,5) | 12 | `b100053_act23_44c5g45.json` | be981bb3e35ea4046919d9db94415667 | 75 / 8 / 600 | p cnf 3118 34951 = 34951 | UNSATISFIABLE / VERIFIED | 2 |

Empty regions: 89 one-cut certificates (depth-1 instance, empty clause) were written for the regions of these classes and of the named supports; 89 of them are verified by `rverify.py`.

## 5. Validation (Evidence; small N; nothing here is a statement for all N)

- **Word level at random hypothesis-satisfying D** (`rval.py`): 21 certificates, 207 instances, N = 30 to 96: 207 UNSAT, 0 SAT.
- **Word level at the feasible D of a tree that stayed FEASIBLE in the region, against the certified tree** (`rwl3.py cert=`): 5 regions, N = 72, 60, 60, 54, 30. The FEASIBLE tree: SAT 4, UNSAT 1. The certified tree at the same D: UNSAT 5.
- **Kill test of the new tree families** (`rkill3.py`): split family F_B (covering, RF), random pairs, hypotheses = H_diag of the two largest diagonal cells; trees T^c(a,c), T*(a,c) for every (a,c), and L1: 4 pairs (N = 30), 229 instances: FEASIBLE 227, UNKNOWN 2; INFEASIBLE 0 (an INFEASIBLE answer would be a soundness bug).
- **Second verifier** (L-QD's `dqverify.py`, no code shared with `rverify.py`): 35 round-3 certificates submitted, 35 accepted (UNSAT + drat-trim VERIFIED): `b100001_act12_L1.json`, `b100001_act13_44c5g45.json`, `b100002_act12_L1.json`, `b100002_act13_44c5g45.json`, `b100003_act12_L1.json`, `b100003_act13_44c5g45.json`, `b100010_act03_L1.json`, `b100011_act03_44c5g45.json`, `b100011_act12_L1.json`, `b100011_act13_44c5g45.json`, `b100012_act03_44c5g45.json`, `b100012_act12_L1.json`, `b100012_act23_44c5g45.json`, `b100017_free_22c3x0123.json`, `b100019_act12_L1.json`, `b100019_act23_44c5g45.json`, `b100023_act03_44c5g45.json`, `b100023_act12_L1.json`, `b100023_act13_44c5g45.json`, `b100053_act02_L1.json`, `b100053_act23_44c5g45.json`, `b1055_act01_00c1.json`, `b1055_act12_33c5g5.json`, `b1055_act13_00c1.json`, `b1055_act23_44c2g5.json`, `b1055_act34_22c3g5.json`, `b2001_act01_44c1g1.json`, `b2001_act03_11c2.json`, `b2001_act03_11c2x.json`, `b2001_act03_11c4g14.json`, `b2001_act04_11c4g4.json`, `b2001_act12_44c1g1.json`, `b2001_act14_11c4g4.json`, `b2004_act01_L1.json`, `b2004_free_11le00_l2none_00c1.json`.

## 6. What is open, with what was tried

**The 4-leaf star with centre (target 3): Open.** Region cover: the orbit {centre, leaf} is empty; the orbit {leaf, leaf} is all of D-space up to the symmetry of the leaves. In that region, one instance per orbit of first words, with first words on the centre rows (0,0), on leaf rows and on the pinned rows (5,5) all included:

| tree family | instances | answer |
|---|---|---|
| single first word, no conditional words | 20 | all FEASIBLE |
| L1 (all 62 first words) | 1 | FEASIBLE at D(0,0) = 0.2 λ, leaves 0.2 λ each |
| hand trees T(a,c) (the scan you asked for) | 14 | all FEASIBLE |
| T^c, T^{ac}, T^pin | 14 each | all FEASIBLE |
| off-diagonal first words with words on A_c | 6 | all FEASIBLE |
| T*(a,c): all 30 conditional words | 14 | all FEASIBLE (five of them after 55 to 131 s) |
| L1 with the T^pin words under every diagonal first word (213 nodes) | 1 | UNKNOWN at 200 s |
| L1 with the T^c words under every diagonal first word (213 nodes) | 1 | UNKNOWN at 200 s |
| sorted sub-region n_1 ≤ n_2 ≤ n_3 ≤ n_4: T^c and T^pin, all 30 first words | 55 | all FEASIBLE |

- A model of T*(a,c) restricts to a model of every tree with that first word and conditional words of the kind "(g,g,g)→c3". So no tree with one diagonal first word and conditional words of this kind closes the region, whatever the cap.
- **Feasible D** (128 points): 37 at the symmetric point D(0,0) = 0.2 λ with four leaves of 0.2 λ; 55 with one heavy leaf (0.43 to 0.79 λ); 24 with one light leaf and three equal heavy leaves; 12 others. n = λ − D(0,0) runs from 0.667 λ to 0.988 λ. None lies in n ≤ 0.65 λ, which agrees with the ref1 result there.
- **Word level at those D** (N = 48 and 60, models brute-force checked): the hand tree T(3,0) at the symmetric point is SAT; T*(0,5) (a centre-row first word with all 30 conditional words) at D(0,0) = 1 row, leaves (1,1,1,4), λ = 8 is SAT; L1 (all 62 first words at once) at the symmetric point is SAT. So these trees have words where the engine says FEASIBLE: the designs are wrong for the star, the caps are not the issue.
- Not tried on the star: growth, splits other than the order of the leaves (n-slices excluded as instructed), two-first-word trees other than through the L1 designs.

**Target 4, open classes.** {4,1,1}: class 0 (the 3-leaf star with centre) and class 10 (one region); T^{ac}(4,5), which closes the other nine, is FEASIBLE in both. Stars with 3, 4, 5 leaves: all open. {4,2}: none closed; these classes have no pinned colour, and the 7 regions (of classes 2867 and 5103) that I reached with T^{ac} gave FEASIBLE or UNKNOWN (cap 12 s) for every first word.

## 7. Not done, trade-offs, process notes

- **The {4,2} classes were not scanned completely.** Done for all of them: the emptiness check of every region. Done in part: L1 inside the region (often UNKNOWN at 8 to 30 s on these supports) and the T^{ac} scan (the table of §4 says how many regions). A {4,2} class listed as Open is undecided by this report.
- **RG inside regions was not run.** RG has join nodes, which `rverify.py` does not implement; such certificates could only be checked by `dqverify.py`.
- **Growth inside regions was not run** (`rgrow3.py` exists; the queued runs became moot when support 55 closed).
- **L2g inside a region** was run in two regions only (UNKNOWN at 300 s). Union designs of 100 to 400 nodes did not decide anything within my caps; small trees did.
- **The hand-tree scan of support 55** at 25 s per tree was mostly UNKNOWN (16 of 21 and 21 of 30 instances in the two regions scanned) and was not continued once the regions closed. In region {1,2} the hand tree T(3,5) is FEASIBLE with 9 conditional nodes active, while T^c(3,5), the same first word with the conditional words on A_5, is the certificate.
- The queue daemon reached its shell limit once (10:41 UTC) and was restarted; the job it was running had a checkpoint and continued.
- Several passes were stopped by me when they were clearly unproductive at their cap (L1 at 30 s on the {4,2} classes; T^pin with two pinned colours at 20 s; "L1 with the T° words" at 75 s, four regions, all UNKNOWN); each is in the scan log.
- One engine or solver process at a time through a restartable queue (`rq3.sh`, `queue3.txt`); assembling the documents and the cover checks ran as a second light Python process.
- Caps were short (12 to 40 s per tree in most scans, 300 s for L2g). An UNKNOWN answer is undecided and nothing more.
- The interim message gave the engine times of the three support-55 kills as 13 s, 58 s and 84 s; the last two are totals over two invocations with checkpoint (cap 15 s, then 75 or 90 s).
- No git command was run, no file of another lane was changed, `RPROOF.md` and `RPROOF2.md` were not edited. L-QT's triangle-rule engine was not used.

## 8. Files (all under `prover/lanes/LQR/`)

- `RPROOF3.md` (assembled by `rfinal3.py` from `RPROOF3_head.md`, `RPROOF3_tail.md`, the certificate files and the logs): statement, tree families, cover "act", tables per region with hypotheses, instance, certificate, md5, cuts, header, CNF md5, verdicts; cover tables; engine answers in the open regions with D; word-level tests; referee checklist; reproduction.
- Certificates of round 3: `certs/b<IDX>_*.json[.gz]` (IDX = 1055, 2001, 2004, 100000 + class).
- New scripts: `rscan3.py` (scan of first words and tree families inside a region), `rgrow3.py`, `rclass3.py`, `rstat3.py`, `rvq3.py`, `rcover3.py` (pair cover and order cover from the certificate files), `rwl3.py`, `rkill3.py`, `rfinal3.py`, `rreport3.py`, `rq3.sh`, `qadd3.py` and the queue fragments `q*.sh`; changed: `rlist.py` (class (b) supports, `load('x')`), `rsum.py` (scheme `act`).
- Logs: `logs/` (copies of the scratch logs: `scan3.jsonl`, `rv.jsonl`, `rval.jsonl`, `rwl3.jsonl`, `rkill3.jsonl`, `cover3.jsonl`, `xv.log`, `queue3.log`).
