# L-QR round 3: the scan of first words on class (b) supports (full diagonal)

Status: written by the lane, unrefereed. Labels: Proved / Certified / Evidence / Open.
`RPROOF.md` (round 1) and `RPROOF2.md` (round 2) are fixed texts and are not changed. This file is self-contained as far as
statements go; proofs of the general lemmas are in `RPROOF.md` §1–§3 (ref1, REF_32) and `LQD/DPROOF.md` (ref1, REF_28, REF_29).

## 0. Setting and statement

Words are balanced maps [N] → [6], λ = N/6. RF = no rainbow hexagon; covering = every (row, colour) cell is hit.
D_pq(a,b) = #{x : p(x) = a, q(x) = b}; agr = trace of D; sc = support inside one of the 20 masks.
**Rule of record:** (u, v) is a non-sc pair of minimum agreement among the non-sc pairs of Π; then any two words p, q of Π
satisfy sc(p,q) or agr(p,q) ≥ agr(u,v).

> **K(S).** For every N there is no covering RF family Π of balanced words [N] → [6] with a pair (u, v) such that, after one
> colour permutation applied to all words (and possibly exchanging the names u and v), supp D_uv = S exactly and (u, v) is of
> minimum agreement among the non-sc pairs of Π.

> **K(S | H).** The same with the extra condition that D_uv satisfies the linear hypotheses H. This is what ONE certified
> instance with hypotheses H proves (Theorem 3.2 of `DPROOF.md`); it is a statement about a region of D-space, for every N.

S is written as six rows of the 6 × 6 pattern (row = colour of u, column = colour of v). All supports of this file contain the
whole diagonal (class (b)). A colour g is **pinned** in S if (g,g) is the only cell of S in row g and in column g (then
D(g,g) = λ); the other colours are **active**.

## 1. Instances and covers

- **Instance** = (S, hypotheses, tree); hypotheses are integer linear inequalities Σ coef(s)·D(s) ≥ 0 on D = D_uv.
- **First word** (a,b)→c: a word p covering a row of (u,v)-type (a,b) ∈ S in colour c (it exists: Π is covering and the type
  is present because supp D_uv = S). **Conditional words below p**, for a set Γ of pairs (g, c3) with (g,g) ∈ S and c3 ≠ g:
  for every (g, c3) ∈ Γ: IF a row of (u,v,p)-type (g,g,g) exists (p has colour g on a row of A_g := {x : u(x) = v(x) = g}),
  a word q covers one such row in colour c3. These are conditional coverage nodes in the sense of `DPROOF.md` §1: the trigger
  type (g,g,g) is not the requirement type of p, and the word exists whenever the trigger holds because Π is covering.
  The trees used, all with a diagonal first word (a,a)→c unless stated:
  - **T(a,c)** (hand tree of rounds 1–2): Γ = {(g,c3) : g ∉ {a,c}, c3 ∉ {a,c,g}}; 12 conditional words, 14 nodes.
  - **T^c(a,c)**: Γ = {(c,c3) : c3 ≠ c}: the conditional words sit on the rows of A_c, c being the colour p used on the
    covered row; 5 words, 7 nodes. **T^{ac}(a,c)**: the same for g ∈ {a,c}; 10 words, 12 nodes.
  - **T^pin(a,c)** (S with pinned colours): Γ = {(g,c3) : g pinned, c3 ≠ g}; 5 words per pinned colour.
  - **T\*(a,c)**: Γ = all 30 pairs; 32 nodes. It contains T(a,c), T^c(a,c), T^{ac}(a,c) and T^pin(a,c) as sub-trees.
  - **T°(a,c)** (S with two pinned colours g, h): Γ = {(g,h), (h,g)}; 4 nodes. This is L-QT's 4-node tree.
  - Off-diagonal first words (a,b)→c, a ≠ b, c ∉ {a,b}, with Γ on g ∉ {a,b,c} (6 words) or on g = c (5 words).
  - **L1**: every first word (a,b)→c, (a,b) ∈ S, c ∉ {a,b}, in one instance, no conditional words (L-QD's design L1);
    **L2g**: L1 with the 12 words of T(a,c) under every diagonal first word (L-QD's design L2g; it contains every T(a,c)).
  RF on every triple of words inside a node, the rule of record on every pair inside a node other than (u,v).
  A sub-tree remark used in §3–§4 (Evidence only): a model of an instance restricts to a model of every instance with the same
  hypotheses and a subset of its nodes closed under parents; so FEASIBLE for L2g gives FEASIBLE for every T(a,c) at the same D.
- **Tree and region are independent** (`RPROOF2.md` §1): any tree may be used with any hypotheses.
- **Cover "act"** (A = active colours of S, |A| ≥ 2). H_act(d,c2): D(d,d) ≥ D(g,g) and D(c2,c2) ≥ D(g,g) for all
  g ∈ A ∖ {d,c2}. Every D satisfies H_act(d,c2) for the two largest of the cells D(g,g), g ∈ A (ties arbitrary).
  If (π, sw) ∈ Stab(S) (image of S equal to S, with transposition if sw = 1) and Π is a counterexample to K(S), then π applied
  to all words (u, v exchanged if sw = 1) is a counterexample whose matrix is the image of D (`RPROOF.md` Lemma 2.1); π maps
  pinned colours to pinned colours and active to active, because being pinned is a property of S that the map preserves.
  So one certified instance per orbit of unordered pairs of A under Stab(S) proves K(S). (For S without pinned colours this is
  the cover "diag" of rounds 1–2. Pinned colours are left out of the comparison because D(g,g) = λ there, which would make
  every region not containing g empty and the remaining regions weaker.)
- **Free**: an instance without hypotheses proves K(S) by itself (no cover, no symmetry).
- **Split** of a region by a linear form h: two certified instances with the hypotheses of the region plus h ≥ 0, resp. −h ≥ 0.
- **Empty clause**: a verified cut whose clause is empty refutes its instance by itself.

## 2. Certification

`rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6, unchanged since round 1): legality of the instance; CNF rebuilt from the
definitions; every stored cut and every image under every instance automorphism re-derived from its integer multipliers in
exact arithmetic; CaDiCaL with DRAT and drat-trim; md5 of the uncompressed certificate and of the CNF, header, clause count.
"Certified" = all cuts verified, `s UNSATISFIABLE`, `s VERIFIED`, header = file count (or one verified cut with empty clause).
The cover of a support is re-derived from the certificate files alone by `rcover3.py` (§4).

## 3. Results for the three named supports

| support | pattern | K(S) | regions (orbits of pairs of active colours) | open regions |
|---|---|---|---|---|
| 1055 sample 55 | `11.11./111.../.11.../1..1../1...1./.....1` | **Certified** | 7 | 0 |
| 2001 J3+J3+(0,3),(3,0) | `1111../111.../111.../1..111/...111/...111` | **Certified** | 5 | 0 |
| 2004 4-leaf star with centre | `11111./11..../1.1.../1..1../1...1./.....1` | **Open** | 2 | 1 |

### 1055  sample 55  `11.11./111.../.11.../1..1../1...1./.....1`  (14 cells; pinned colours: 5; |Stab(S)| = 4)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(0,1) (14 nodes) | `b1055_act01_00c1.json` | `1a0902109cb031d4944d9b1db2930585` | 21 / 4 / 84 | — | — | one verified cut with EMPTY clause | not needed |
| {0,2} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4) | T(0,1) (14 nodes) | `b1055_act02_00c1.json` | `e81c7ca464ffcc9387cc18a76784db51` | 21 / 4 / 84 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} {0,4} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(0,1) (14 nodes) | `b1055_act03_00c1.json` | `f090f878c6866d8804397f1c9a94da6f` | 21 / 2 / 42 | — | — | one verified cut with EMPTY clause | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4) | T^c(3,5) (7 nodes) | `b1055_act12_33c5g5.json` | `a9f78dc2ae5beb4bd59dd3f2e2699bcd` | 310 / 2 / 620 | `p cnf 2277 21984` = 21984 | `6be7cd96e998ce493d24b1b4a09aabad` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(0,1) (14 nodes) | `b1055_act13_00c1.json` | `0cf50787eefaa9a677af02ab6104c29c` | 21 / 2 / 42 | — | — | one verified cut with EMPTY clause | not needed |
| {2,3} {2,4} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4) | T^pin(4,2) [words on A_g, g ∈ {5}] (7 nodes) | `b1055_act23_44c2g5.json` | `8b92a45e19b0b40241eeaa983c1fe83a` | 1221 / 2 / 2442 | `p cnf 3025 28200` = 28200 | `48f6d2aa78cd2a384c19c2db25edd36c` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2) | T^pin(2,3) [words on A_g, g ∈ {5}] (7 nodes) | `b1055_act34_22c3g5.json` | `3fe501b6698536f8445c1aa172a7e885` | 1907 / 2 / 3814 | `p cnf 3150 30272` = 30272 | `6c7a018addb19d280c8a1ba24b76739e` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 10 of 10 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b1055_act01_00c1.json` | 012345 | no |  |
| {0,2} | `b1055_act02_00c1.json` | 012345 | no |  |
| {0,3} | `b1055_act03_00c1.json` | 012345 | no |  |
| {0,4} | `b1055_act03_00c1.json` | 012435 | no |  |
| {1,2} | `b1055_act12_33c5g5.json` | 012345 | no |  |
| {1,3} | `b1055_act13_00c1.json` | 012345 | no |  |
| {1,4} | `b1055_act13_00c1.json` | 012435 | no |  |
| {2,3} | `b1055_act23_44c2g5.json` | 012345 | no |  |
| {2,4} | `b1055_act23_44c2g5.json` | 012435 | no |  |
| {3,4} | `b1055_act34_22c3g5.json` | 012345 | no |  |

Result: **K(S) Certified.**

### 2001  J3+J3+(0,3),(3,0)  `1111../111.../111.../1..111/...111/...111`  (20 cells; pinned colours: none; |Stab(S)| = 16)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} {3,4} {3,5} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T^c(4,1) (7 nodes) | `b2001_act01_44c1g1.json` | `280d0732b4b2e8fa647c5f80197a9597` | 76 / 2 / 152 | `p cnf 1757 18714` = 18714 | `a1ae0a3b37cffb13fcb4cd40977fca08` | s UNSATISFIABLE | s VERIFIED |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T^{ac}(1,4) (12 nodes) | `b2001_act03_11c4g14.json` | `3eb7ca86e6ec2138081ef91ca641e5e4` | 101 / 2 / 202 | `p cnf 2826 33486` = 33486 | `fb99fd4a4f010cd9dbac246a655a00e7` | s UNSATISFIABLE | s VERIFIED |
| {0,3} (second certificate) | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T*(1,2) (32 nodes) | `b2001_act03_11c2x.json` | `8b8005adc8dac2e8fc31d390fcb68b40` | 573 / 4 / 2292 | `p cnf 15074 141880` = 141880 | `a944c4e9d9462e1a20385c0fa82b3a0d` | s UNSATISFIABLE | s VERIFIED |
| {0,3} (second certificate) | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,2) (14 nodes) | `b2001_act03_11c2.json` | `f2b2d1f9895ebe3fb28ca5f0d137be0f` | 197 / 4 / 788 | `p cnf 5903 55705` = 55705 | `d2c91f9883558d9b3a7ef92e27381d3c` | s UNSATISFIABLE | s VERIFIED |
| {0,4} {0,5} {1,3} {2,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T^c(1,4) (7 nodes) | `b2001_act04_11c4g4.json` | `f4db0d43ff3fdbfc0b21b5de89daff8a` | 85 / 2 / 170 | `p cnf 1749 18677` = 18677 | `dada7cdfa0301f1640b95560644d8713` | s UNSATISFIABLE | s VERIFIED |
| {1,2} {4,5} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T^c(4,1) (7 nodes) | `b2001_act12_44c1g1.json` | `3b9ac96f52ad4773a655b8c2bd9c249c` | 237 / 2 / 474 | `p cnf 2906 25912` = 25912 | `e62f317935256ba851fc5c6f02ea250a` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {1,5} {2,4} {2,5} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T^c(1,4) (7 nodes) | `b2001_act14_11c4g4.json` | `151b1c45b7bbd9846ee2451bc6e533af` | 193 / 2 / 386 | `p cnf 2542 23642` = 23642 | `c2e531db36fe3c8ecd6e2dfb225285f6` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 15 of 15 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b2001_act01_44c1g1.json` | 012345 | no |  |
| {0,2} | `b2001_act01_44c1g1.json` | 021345 | no |  |
| {0,3} | `b2001_act03_11c2.json` | 012345 | no |  |
| {0,4} | `b2001_act04_11c4g4.json` | 012345 | no |  |
| {0,5} | `b2001_act04_11c4g4.json` | 012354 | no |  |
| {1,2} | `b2001_act12_44c1g1.json` | 012345 | no |  |
| {1,3} | `b2001_act04_11c4g4.json` | 345012 | no |  |
| {1,4} | `b2001_act14_11c4g4.json` | 012345 | no |  |
| {1,5} | `b2001_act14_11c4g4.json` | 012354 | no |  |
| {2,3} | `b2001_act04_11c4g4.json` | 345021 | no |  |
| {2,4} | `b2001_act14_11c4g4.json` | 021345 | no |  |
| {2,5} | `b2001_act14_11c4g4.json` | 021354 | no |  |
| {3,4} | `b2001_act01_44c1g1.json` | 345012 | no |  |
| {3,5} | `b2001_act01_44c1g1.json` | 354012 | no |  |
| {4,5} | `b2001_act12_44c1g1.json` | 345012 | no |  |

Result: **K(S) Certified.**

### 2004  4-leaf star with centre  `11111./11..../1.1.../1..1../1...1./.....1`  (14 cells; pinned colours: 5; |Stab(S)| = 48)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} {0,3} {0,4} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | L1 (all 62 first words, no conditional words) (63 nodes) | `b2004_act01_L1.json` | `71c058909c8f7dd9ae75d6d4dfa91ba7` | 1241 / 12 / 14892 | — | — | one verified cut with EMPTY clause | not needed |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | | | | | | | | **open** | |

Result: **K(S) Open**: 1 of 2 regions open; K(S | region) is Certified for the regions with a verified certificate above.

Engine answers in the open regions (Evidence; FEASIBLE and UNKNOWN are answers about one instance, not about families). "active" = conditional nodes whose trigger type is present; "defect" = 6 − largest mass of D inside one sc mask (units of λ); D in units of λ, rows = colour of u.

| region | instance | nodes | engine | seconds | cuts | active | defect | D (FEASIBLE: the solution; growth: the last feasible round) |
|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | each single first word (a,b)→c without conditional words, one per orbit: 20 instances | 2 | FEASIBLE 20 | | | | | |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(0,1) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 1 | 58 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(0,3) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 2 | 71 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(0,5) | 7 | FEASIBLE | 0 | 26 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(1,0) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 2 | 85 | 5 | 0.33 | 0.083 0.083 0.083 0.083 0.667 . / 0.083 0.917 . . . . / 0.083 . 0.917 . . . / 0.083 . . 0.917 . . / 0.667 . . . 0.333 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(1,2) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 4 | 117 | 5 | 0.86 | 0.143 0.214 0.214 0.214 0.214 . / 0.214 0.786 . . . . / 0.214 . 0.786 . . . / 0.214 . . 0.786 . . / 0.214 . . . 0.786 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(1,3) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 3 | 91 | 5 | 0.50 | 0.125 0.125 0.125 0.500 0.125 . / 0.125 0.875 . . . . / 0.125 . 0.875 . . . / 0.500 . . 0.500 . . / 0.125 . . . 0.875 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(1,5) | 7 | FEASIBLE | 2 | 55 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(3,0) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 3 | 79 | 5 | 0.74 | 0.105 0.105 0.263 0.263 0.263 . / 0.105 0.895 . . . . / 0.263 . 0.737 . . . / 0.263 . . 0.737 . . / 0.263 . . . 0.737 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(3,1) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 2 | 85 | 5 | 0.38 | 0.095 0.095 0.095 0.619 0.095 . / 0.095 0.905 . . . . / 0.095 . 0.905 . . . / 0.619 . . 0.381 . . / 0.095 . . . 0.905 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(3,4) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 2 | 73 | 5 | 0.33 | 0.167 0.083 0.083 0.583 0.083 . / 0.083 0.917 . . . . / 0.083 . 0.917 . . . / 0.583 . . 0.417 . . / 0.083 . . . 0.917 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(3,5) | 7 | FEASIBLE | 1 | 50 | 5 | 0.33 | 0.083 0.083 0.083 0.667 0.083 . / 0.083 0.917 . . . . / 0.083 . 0.917 . . . / 0.667 . . 0.333 . . / 0.083 . . . 0.917 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(5,0) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 0 | 26 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(5,1) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 1 | 45 | 5 | 0.57 | 0.143 0.143 0.143 0.429 0.143 . / 0.143 0.857 . . . . / 0.143 . 0.857 . . . / 0.429 . . 0.571 . . / 0.143 . . . 0.857 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin(5,3) [words on A_g, g ∈ {5}] | 7 | FEASIBLE | 0 | 28 | 5 | 0.40 | 0.100 0.100 0.100 0.600 0.100 . / 0.100 0.900 . . . . / 0.100 . 0.900 . . . / 0.600 . . 0.400 . . / 0.100 . . . 0.900 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(0,1) | 7 | FEASIBLE | 0 | 28 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(0,3) | 7 | FEASIBLE | 0 | 28 | 5 | 0.36 | 0.091 0.091 0.091 0.636 0.091 . / 0.091 0.909 . . . . / 0.091 . 0.909 . . . / 0.636 . . 0.364 . . / 0.091 . . . 0.909 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(1,0) | 7 | FEASIBLE | 0 | 31 | 0 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(1,2) | 7 | FEASIBLE | 0 | 37 | 0 | 0.71 | 0.059 0.059 0.294 0.294 0.294 . / 0.059 0.941 . . . . / 0.294 . 0.706 . . . / 0.294 . . 0.706 . . / 0.294 . . . 0.706 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(1,3) | 7 | FEASIBLE | 0 | 30 | 0 | 0.40 | 0.100 0.100 0.100 0.600 0.100 . / 0.100 0.900 . . . . / 0.100 . 0.900 . . . / 0.600 . . 0.400 . . / 0.100 . . . 0.900 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(3,0) | 7 | FEASIBLE | 0 | 28 | 5 | 0.36 | 0.091 0.091 0.091 0.636 0.091 . / 0.091 0.909 . . . . / 0.091 . 0.909 . . . / 0.636 . . 0.364 . . / 0.091 . . . 0.909 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(3,1) | 7 | FEASIBLE | 0 | 32 | 0 | 0.71 | 0.059 0.294 0.059 0.294 0.294 . / 0.294 0.706 . . . . / 0.059 . 0.941 . . . / 0.294 . . 0.706 . . / 0.294 . . . 0.706 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(3,4) | 7 | FEASIBLE | 0 | 28 | 0 | 0.40 | 0.100 0.100 0.100 0.100 0.600 . / 0.100 0.900 . . . . / 0.100 . 0.900 . . . / 0.100 . . 0.900 . . / 0.600 . . . 0.400 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(5,0) | 7 | FEASIBLE | 0 | 26 | 0 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(5,1) | 7 | FEASIBLE | 0 | 28 | 0 | 0.71 | 0.059 0.294 0.059 0.294 0.294 . / 0.294 0.706 . . . . / 0.059 . 0.941 . . . / 0.294 . . 0.706 . . / 0.294 . . . 0.706 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c(5,3) | 7 | FEASIBLE | 0 | 28 | 0 | 0.63 | 0.158 0.158 0.158 0.368 0.158 . / 0.158 0.842 . . . . / 0.158 . 0.842 . . . / 0.368 . . 0.632 . . / 0.158 . . . 0.842 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | L1 (all 62 first words, no conditional words) | 63 | FEASIBLE | 1 | 1240 | 0 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(0,1) | 12 | FEASIBLE | 1 | 36 | 10 | 0.67 | 0.333 0.167 0.167 0.167 0.167 . / 0.167 0.833 . . . . / 0.167 . 0.833 . . . / 0.167 . . 0.833 . . / 0.167 . . . 0.833 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(0,3) | 12 | FEASIBLE | 1 | 36 | 10 | 0.33 | 0.167 0.083 0.083 0.583 0.083 . / 0.083 0.917 . . . . / 0.083 . 0.917 . . . / 0.583 . . 0.417 . . / 0.083 . . . 0.917 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(0,5) | 12 | FEASIBLE | 1 | 32 | 10 | 0.67 | 0.333 0.167 0.167 0.167 0.167 . / 0.167 0.833 . . . . / 0.167 . 0.833 . . . / 0.167 . . 0.833 . . / 0.167 . . . 0.833 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(1,0) | 12 | FEASIBLE | 1 | 53 | 0 | 0.71 | 0.059 0.294 0.059 0.294 0.294 . / 0.294 0.706 . . . . / 0.059 . 0.941 . . . / 0.294 . . 0.706 . . / 0.294 . . . 0.706 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(1,2) | 12 | FEASIBLE | 1 | 56 | 5 | 0.88 | 0.031 0.265 0.173 0.265 0.265 . / 0.265 0.735 . . . . / 0.173 . 0.827 . . . / 0.265 . . 0.735 . . / 0.265 . . . 0.735 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(1,3) | 12 | FEASIBLE | 1 | 40 | 5 | 0.40 | 0.100 0.100 0.100 0.600 0.100 . / 0.100 0.900 . . . . / 0.100 . 0.900 . . . / 0.600 . . 0.400 . . / 0.100 . . . 0.900 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(1,5) | 12 | FEASIBLE | 6 | 174 | 10 | 0.67 | 0.074 0.296 0.037 0.296 0.296 . / 0.296 0.704 . . . . / 0.037 . 0.963 . . . / 0.296 . . 0.704 . . / 0.296 . . . 0.704 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(3,0) | 12 | FEASIBLE | 1 | 36 | 10 | 0.33 | 0.167 0.083 0.083 0.583 0.083 . / 0.083 0.917 . . . . / 0.083 . 0.917 . . . / 0.583 . . 0.417 . . / 0.083 . . . 0.917 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(3,1) | 12 | FEASIBLE | 2 | 66 | 5 | 0.71 | 0.059 0.294 0.059 0.294 0.294 . / 0.294 0.706 . . . . / 0.059 . 0.941 . . . / 0.294 . . 0.706 . . / 0.294 . . . 0.706 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(3,4) | 12 | FEASIBLE | 0 | 36 | 5 | 0.40 | 0.100 0.100 0.100 0.100 0.600 . / 0.100 0.900 . . . . / 0.100 . 0.900 . . . / 0.100 . . 0.900 . . / 0.600 . . . 0.400 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(3,5) | 12 | FEASIBLE | 1 | 40 | 5 | 0.50 | 0.125 0.125 0.125 0.500 0.125 . / 0.125 0.875 . . . . / 0.125 . 0.875 . . . / 0.500 . . 0.500 . . / 0.125 . . . 0.875 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(5,0) | 12 | FEASIBLE | 2 | 71 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(5,1) | 12 | FEASIBLE | 7 | 192 | 5 | 0.70 | 0.050 0.300 0.050 0.300 0.300 . / 0.300 0.700 . . . . / 0.050 . 0.950 . . . / 0.300 . . 0.700 . . / 0.300 . . . 0.700 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^{ac}(5,3) | 12 | FEASIBLE | 2 | 55 | 5 | 0.63 | 0.158 0.158 0.158 0.368 0.158 . / 0.158 0.842 . . . . / 0.158 . 0.842 . . . / 0.368 . . 0.632 . . / 0.158 . . . 0.842 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | (0,1)→2 [conditional words on the rows of A_g, g ∈ {2}, every colour] | 7 | FEASIBLE | 0 | 31 | 0 | 0.71 | 0.071 0.071 0.286 0.286 0.286 . / 0.071 0.929 . . . . / 0.286 . 0.714 . . . / 0.286 . . 0.714 . . / 0.286 . . . 0.714 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | (0,1)→3 [conditional words on the rows of A_g, g ∈ {3}, every colour] | 7 | FEASIBLE | 0 | 30 | 0 | 0.57 | 0.143 0.143 0.143 0.429 0.143 . / 0.143 0.857 . . . . / 0.143 . 0.857 . . . / 0.429 . . 0.571 . . / 0.143 . . . 0.857 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | (0,1)→5 [conditional words on the rows of A_g, g ∈ {5}, every colour] | 7 | FEASIBLE | 2 | 84 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | (0,3)→1 [conditional words on the rows of A_g, g ∈ {1}, every colour] | 7 | FEASIBLE | 0 | 32 | 0 | 0.71 | 0.071 0.286 0.071 0.286 0.286 . / 0.286 0.714 . . . . / 0.071 . 0.929 . . . / 0.286 . . 0.714 . . / 0.286 . . . 0.714 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | (0,3)→4 [conditional words on the rows of A_g, g ∈ {4}, every colour] | 7 | FEASIBLE | 0 | 28 | 0 | 0.57 | 0.143 0.143 0.143 0.143 0.429 . / 0.143 0.857 . . . . / 0.143 . 0.857 . . . / 0.143 . . 0.857 . . / 0.429 . . . 0.571 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | (0,3)→5 [conditional words on the rows of A_g, g ∈ {5}, every colour] | 7 | FEASIBLE | 0 | 31 | 5 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(0,1) | 14 | FEASIBLE | 13 | 346 | 9 | 0.50 | 0.125 0.125 0.125 0.125 0.500 . / 0.125 0.875 . . . . / 0.125 . 0.875 . . . / 0.125 . . 0.875 . . / 0.500 . . . 0.500 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(0,3) | 14 | FEASIBLE | 7 | 221 | 9 | 0.50 | 0.126 0.126 0.126 0.126 0.496 . / 0.126 0.874 . . . . / 0.126 . 0.874 . . . / 0.126 . . 0.874 . . / 0.496 . . . 0.504 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(0,5) | 14 | FEASIBLE | 8 | 207 | 9 | 0.69 | 0.038 0.038 0.308 0.308 0.308 . / 0.038 0.962 . . . . / 0.308 . 0.692 . . . / 0.308 . . 0.692 . . / 0.308 . . . 0.692 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(1,0) | 14 | FEASIBLE | 11 | 297 | 9 | 0.29 | 0.071 0.071 0.071 0.071 0.714 . / 0.071 0.929 . . . . / 0.071 . 0.929 . . . / 0.071 . . 0.929 . . / 0.714 . . . 0.286 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(1,2) | 14 | FEASIBLE | 20 | 423 | 9 | 0.69 | 0.034 0.034 0.311 0.311 0.311 . / 0.034 0.966 . . . . / 0.311 . 0.689 . . . / 0.311 . . 0.689 . . / 0.311 . . . 0.689 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(1,3) | 14 | FEASIBLE | 7 | 262 | 9 | 0.32 | 0.080 0.080 0.080 0.680 0.080 . / 0.080 0.920 . . . . / 0.080 . 0.920 . . . / 0.680 . . 0.320 . . / 0.080 . . . 0.920 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(1,5) | 14 | FEASIBLE | 9 | 264 | 9 | 0.69 | 0.038 0.308 0.038 0.308 0.308 . / 0.308 0.692 . . . . / 0.038 . 0.962 . . . / 0.308 . . 0.692 . . / 0.308 . . . 0.692 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(3,0) | 14 | FEASIBLE | 2 | 91 | 12 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(3,1) | 14 | FEASIBLE | 13 | 387 | 9 | 0.25 | 0.062 0.062 0.062 0.750 0.062 . / 0.062 0.938 . . . . / 0.062 . 0.938 . . . / 0.750 . . 0.250 . . / 0.062 . . . 0.938 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(3,4) | 14 | FEASIBLE | 11 | 288 | 9 | 0.21 | 0.053 0.053 0.053 0.789 0.053 . / 0.053 0.947 . . . . / 0.053 . 0.947 . . . / 0.789 . . 0.211 . . / 0.053 . . . 0.947 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(3,5) | 14 | FEASIBLE | 6 | 184 | 9 | 0.35 | 0.088 0.088 0.088 0.588 0.147 . / 0.088 0.912 . . . . / 0.088 . 0.912 . . . / 0.588 . . 0.412 . . / 0.147 . . . 0.853 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(5,0) | 14 | FEASIBLE | 8 | 212 | 9 | 0.35 | 0.087 0.087 0.087 0.087 0.652 . / 0.087 0.913 . . . . / 0.087 . 0.913 . . . / 0.087 . . 0.913 . . / 0.652 . . . 0.348 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(5,1) | 14 | FEASIBLE | 9 | 254 | 12 | 0.69 | 0.041 0.306 0.041 0.306 0.306 . / 0.306 0.694 . . . . / 0.041 . 0.959 . . . / 0.306 . . 0.694 . . / 0.306 . . . 0.694 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T(5,3) | 14 | FEASIBLE | 13 | 328 | 12 | 0.35 | 0.087 0.087 0.087 0.652 0.087 . / 0.087 0.913 . . . . / 0.087 . 0.913 . . . / 0.652 . . 0.348 . . / 0.087 . . . 0.913 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(0,1) | 32 | UNKNOWN | 41 | 1112 |  |  |  |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(0,3) | 32 | FEASIBLE | 16 | 522 | 20 | 0.29 | 0.071 0.071 0.071 0.071 0.714 . / 0.071 0.929 . . . . / 0.071 . 0.929 . . . / 0.071 . . 0.929 . . / 0.714 . . . 0.286 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(0,5) | 32 | FEASIBLE | 8 | 260 | 20 | 0.50 | 0.125 0.125 0.125 0.125 0.500 . / 0.125 0.875 . . . . / 0.125 . 0.875 . . . / 0.125 . . 0.875 . . / 0.500 . . . 0.500 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(1,0) | 32 | FEASIBLE | 34 | 895 | 20 | 0.50 | 0.125 0.125 0.125 0.125 0.500 . / 0.125 0.875 . . . . / 0.125 . 0.875 . . . / 0.125 . . 0.875 . . / 0.500 . . . 0.500 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(1,2) | 32 | UNKNOWN | 40 | 1071 |  |  |  |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(1,3) | 32 | UNKNOWN | 40 | 1221 |  |  |  |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(1,5) | 32 | UNKNOWN | 43 | 1037 |  |  |  |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(3,0) | 32 | FEASIBLE | 10 | 314 | 20 | 0.50 | 0.125 0.125 0.125 0.125 0.500 . / 0.125 0.875 . . . . / 0.125 . 0.875 . . . / 0.125 . . 0.875 . . / 0.500 . . . 0.500 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(3,1) | 32 | FEASIBLE | 34 | 962 | 25 | 0.29 | 0.214 0.071 0.071 0.571 0.071 . / 0.071 0.929 . . . . / 0.071 . 0.929 . . . / 0.571 . . 0.429 . . / 0.071 . . . 0.929 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(3,4) | 32 | FEASIBLE | 14 | 446 | 20 | 0.29 | 0.143 0.071 0.071 0.643 0.071 . / 0.071 0.929 . . . . / 0.071 . 0.929 . . . / 0.643 . . 0.357 . . / 0.071 . . . 0.929 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(3,5) | 32 | FEASIBLE | 17 | 477 | 20 | 0.24 | 0.176 0.059 0.059 0.647 0.059 . / 0.059 0.941 . . . . / 0.059 . 0.941 . . . / 0.647 . . 0.353 . . / 0.059 . . . 0.941 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(5,0) | 32 | FEASIBLE | 8 | 243 | 25 | 0.40 | 0.200 0.100 0.100 0.100 0.500 . / 0.100 0.900 . . . . / 0.100 . 0.900 . . . / 0.100 . . 0.900 . . / 0.500 . . . 0.500 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(5,1) | 32 | UNKNOWN | 40 | 986 |  |  |  |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(5,3) | 32 | FEASIBLE | 22 | 625 | 20 | 0.33 | 0.083 0.083 0.083 0.667 0.083 . / 0.083 0.917 . . . . / 0.083 . 0.917 . . . / 0.667 . . 0.333 . . / 0.083 . . . 0.917 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | L1 (all 62 first words) with the words of T^pin under every diagonal first word | 213 | UNKNOWN | 201 | 3975 |  |  |  |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | L1 (all 62 first words) with the words of T^c under every diagonal first word | 213 | UNKNOWN | 211 | 1560 |  |  |  |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(0,1) | 32 | FEASIBLE | 113 | 1855 | 20 | 0.29 | 0.071 0.071 0.071 0.714 0.071 . / 0.071 0.929 . . . . / 0.071 . 0.929 . . . / 0.714 . . 0.286 . . / 0.071 . . . 0.929 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(1,2) | 32 | FEASIBLE | 84 | 1522 | 20 | 0.67 | 0.013 0.325 0.013 0.325 0.325 . / 0.325 0.675 . . . . / 0.013 . 0.988 . . . / 0.325 . . 0.675 . . / 0.325 . . . 0.675 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(1,3) | 32 | FEASIBLE | 55 | 1431 | 20 | 0.29 | 0.071 0.071 0.071 0.714 0.071 . / 0.071 0.929 . . . . / 0.071 . 0.929 . . . / 0.714 . . 0.286 . . / 0.071 . . . 0.929 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(1,5) | 32 | FEASIBLE | 131 | 1801 | 30 | 0.62 | 0.016 0.295 0.016 0.295 0.377 . / 0.295 0.705 . . . . / 0.016 . 0.984 . . . / 0.295 . . 0.705 . . / 0.377 . . . 0.623 . / . . . . . 1.000 |
| {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T*(5,1) | 32 | FEASIBLE | 112 | 1641 | 20 | 0.67 | 0.008 0.328 0.008 0.328 0.328 . / 0.328 0.672 . . . . / 0.008 . 0.992 . . . / 0.328 . . 0.672 . . / 0.328 . . . 0.672 . / . . . . . 1.000 |

Runs in other regions (Evidence unless a certificate is named). ord:wxyz = D(w,w) ≥ D(x,x) ≥ D(y,y) ≥ D(z,z); "free + h" = the single hypothesis h.

| region | extra hypothesis | tree family | instances by answer | seconds (largest) | certificate |
|---|---|---|---|---|---|
| free | 11 ≤ 00 | single first word, no conditional words | INFEASIBLE 1 | 0 | `b2004_free_11le00_l2none_00c1.json` |
| ord:1234 |  | T^c | FEASIBLE 25 | 4 |  |
| ord:1234 |  | T^pin | FEASIBLE 30 | 31 |  |

## 4. The classes of L-QC's depth-1 residue of shape {4,1,1}, {4,2} and the stars with centre

Source: `LQC/residue_depth1_feasible.json` (keys 100000 + class number); the 32 classes of these shapes that L-QC's depth-2 sample had not killed.

| class | shape | pattern | regions | empty (one-cut certificate) | closed by L1 inside the region | closed by another design | open | of the open ones, scanned with single-first-word trees | K(S) |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 411 | `1111../11..../1.1.../1..1../....1./.....1` | 2 | 1 | 0 | 0 | 1 | 1 | Open |
| 1 | 411 | `11.1../.11.../1.1.../1..1../....1./.....1` | 4 | 2 | 1 | 1 | 0 | 0 | **Certified** |
| 2 | 411 | `1111../.11.../1.1.../1..1../....1./.....1` | 6 | 4 | 1 | 1 | 0 | 0 | **Certified** |
| 3 | 411 | `1111../111.../1.1.../1..1../....1./.....1` | 4 | 2 | 1 | 1 | 0 | 0 | **Certified** |
| 10 | 411 | `11.1../111.../.11.../1..1../....1./.....1` | 4 | 2 | 1 | 0 | 1 | 1 | Open |
| 11 | 411 | `1.11../111.../.11.../1..1../....1./.....1` | 4 | 1 | 1 | 2 | 0 | 0 | **Certified** |
| 12 | 411 | `1111../111.../.11.../1..1../....1./.....1` | 6 | 3 | 1 | 2 | 0 | 0 | **Certified** |
| 17 | 411 | `111.../11.1../.11.../1..1../....1./.....1` | 3 | 2 | 0 | 0 | 1 | 0 | **Certified** |
| 19 | 411 | `1111../11.1../.11.../1..1../....1./.....1` | 6 | 4 | 1 | 1 | 0 | 0 | **Certified** |
| 23 | 411 | `1111../111.../111.../1..1../....1./.....1` | 4 | 1 | 1 | 2 | 0 | 0 | **Certified** |
| 53 | 411 | `1111../1111../111.../11.1../....1./.....1` | 3 | 1 | 1 | 1 | 0 | 0 | **Certified** |
| 61 | 51 | `11111./11..../1.1.../1..1../1...1./.....1` | 2 | 1 | 0 | 0 | 1 | 1 | Open |
| 2839 | 6 | `111111/11..../1.1.../1..1../1...1./1....1` | 2 | 1 | 0 | 0 | 1 | 1 | Open |
| 2867 | 42 | `1..111/.11.../.11.../1..1../1...1./1....1` | 5 | 2 | 0 | 0 | 3 | 3 | Open |
| 5103 | 42 | `1.1..1/.1.1../..1.1./.1.1../1...1./1....1` | 8 | 3 | 0 | 0 | 5 | 4 | Open |
| 5104 | 42 | `1.1.11/.1.1../..1.1./.1.1../1...1./1....1` | 11 | 6 | 0 | 0 | 5 | 0 | Open |
| 5405 | 42 | `1.1.11/.1.1../1.1.1./.1.1../1...1./1....1` | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 8492 | 42 | `1.1.../.1.1../1.1.11/.1.1../1...1./1....1` | 6 | 3 | 0 | 0 | 3 | 0 | Open |
| 8493 | 42 | `1.1.1./.1.1../1.1.11/.1.1../1...1./1....1` | 11 | 6 | 0 | 0 | 5 | 0 | Open |
| 8494 | 42 | `1.1.11/.1.1../1.1.11/.1.1../1...1./1....1` | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 47638 | 42 | `11...1/11..1./..11../..11../.1..1./1....1` | 7 | 3 | 0 | 0 | 4 | 0 | Open |
| 47639 | 42 | `1...11/11..1./..11../..11../.1..1./1....1` | 8 | 2 | 0 | 0 | 6 | 0 | Open |
| 47640 | 42 | `11..11/11..1./..11../..11../.1..1./1....1` | 11 | 5 | 0 | 0 | 6 | 0 | Open |
| 47645 | 42 | `11..1./11...1/..11../..11../.1..1./1....1` | 6 | 3 | 0 | 0 | 3 | 0 | Open |
| 47647 | 42 | `11..11/11...1/..11../..11../.1..1./1....1` | 11 | 6 | 0 | 0 | 5 | 0 | Open |
| 47650 | 42 | `11..11/11..11/..11../..11../.1..1./1....1` | 7 | 3 | 0 | 0 | 4 | 0 | Open |
| 49934 | 42 | `1.11.1/.1..1./1.11../1.11../.1..1./1....1` | 8 | 2 | 0 | 0 | 6 | 0 | Open |
| 54549 | 42 | `1.11.1/.1..1./1.1..1/1.11../.1..1./1....1` | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 55976 | 42 | `1.11../.1..1./1.11.1/1.11../.1..1./1....1` | 8 | 3 | 0 | 0 | 5 | 0 | Open |
| 55977 | 42 | `1.1..1/.1..1./1.11.1/1.11../.1..1./1....1` | 7 | 3 | 0 | 0 | 4 | 0 | Open |
| 55979 | 42 | `1.11.1/.1..1./1.11.1/1.11../.1..1./1....1` | 11 | 3 | 0 | 0 | 8 | 0 | Open |
| 250988 | 42 | `1....1/.1111./.1111./.111../.11.1./1....1` | 6 | 1 | 0 | 0 | 5 | 0 | Open |

Certified: 9 of 32 classes (1, 2, 3, 11, 12, 17, 19, 23, 53).

### 100001  L-QC class 1  `11.1../.11.../1.1.../1..1../....1./.....1`  (11 cells; pinned colours: 4, 5; |Stab(S)| = 4)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100001_act01_l2none_00c1.json` | `656b95c1fef348fd87ebb926d009df4e` | 18 / 2 / 36 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | T(0,1) (2 nodes) | `b100001_act03_l2none_00c1.json` | `1cc3ca43d04542e60d0f983d174c4fb4` | 18 / 2 / 36 | — | — | one verified cut with EMPTY clause | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3) | L1 (all 50 first words, no conditional words) (51 nodes) | `b100001_act12_L1.json` | `308c477fd921de4f23f1e5beae20f399` | 867 / 4 / 3468 | `p cnf 9000 48455` = 48455 | `dd9dbe1d2515c9edbf536aba1c2dbf0c` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100001_act13_44c5g45.json` | `d17913916259d00e00401e98a39b3fe8` | 265 / 1 / 265 | `p cnf 2770 32696` = 32696 | `083e8e60c874cd70f25eb0753e58eee2` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100001_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100001_act01_l2none_00c1.json` | 021345 | yes |  |
| {0,3} | `b100001_act03_l2none_00c1.json` | 012345 | no |  |
| {1,2} | `b100001_act12_L1.json` | 012345 | no |  |
| {1,3} | `b100001_act13_44c5g45.json` | 012345 | no |  |
| {2,3} | `b100001_act13_44c5g45.json` | 021345 | yes |  |

Result: **K(S) Certified.**

### 100002  L-QC class 2  `1111../.11.../1.1.../1..1../....1./.....1`  (12 cells; pinned colours: 4, 5; |Stab(S)| = 2)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100002_act01_l2none_00c1.json` | `80b97ba626d920d953a8ecd87d1f82fa` | 19 / 2 / 38 | — | — | one verified cut with EMPTY clause | not needed |
| {0,2} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | T(0,1) (2 nodes) | `b100002_act02_l2none_00c1.json` | `c8a7a1bfa47598cf199b996a29e475e6` | 19 / 2 / 38 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | T(0,1) (2 nodes) | `b100002_act03_l2none_00c1.json` | `9404fdae66dd8e03c5140ea89cdfec19` | 19 / 2 / 38 | — | — | one verified cut with EMPTY clause | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3) | L1 (all 54 first words, no conditional words) (55 nodes) | `b100002_act12_L1.json` | `b37581cbd66d9ec3b4ee6d57a0a929c2` | 1000 / 2 / 2000 | `p cnf 10044 53025` = 53025 | `428f9cfb9c492c46b1ba28edd95f8e6f` | s UNSATISFIABLE | s VERIFIED |
| {1,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100002_act13_44c5g45.json` | `5c540e3932f9965df551ecfae23b0351` | 449 / 1 / 449 | `p cnf 3499 37230` = 37230 | `03a9fd869eabf61c1e31862b0c227246` | s UNSATISFIABLE | s VERIFIED |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1); D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1) | T(0,1) (2 nodes) | `b100002_act23_l2none_00c1.json` | `817a816de8eb0f0e145feda812e79a29` | 19 / 2 / 38 | — | — | one verified cut with EMPTY clause | not needed |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100002_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100002_act02_l2none_00c1.json` | 012345 | no |  |
| {0,3} | `b100002_act03_l2none_00c1.json` | 012345 | no |  |
| {1,2} | `b100002_act12_L1.json` | 012345 | no |  |
| {1,3} | `b100002_act13_44c5g45.json` | 012345 | no |  |
| {2,3} | `b100002_act23_l2none_00c1.json` | 012345 | no |  |

Result: **K(S) Certified.**

### 100003  L-QC class 3  `1111../111.../1.1.../1..1../....1./.....1`  (13 cells; pinned colours: 4, 5; |Stab(S)| = 4)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100003_act01_l2none_00c1.json` | `69d4c808637bdf153a27ce0a7593cb43` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | T(0,1) (2 nodes) | `b100003_act03_l2none_00c1.json` | `04ddc98bffb833ce5f08a72e94d9a50b` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3) | L1 (all 58 first words, no conditional words) (59 nodes) | `b100003_act12_L1.json` | `fdfce1008ddc77d440dadd6e243d6058` | 1121 / 4 / 4484 | `p cnf 11136 57707` = 57707 | `c733764ab09b6f3a3d791b4c20c306df` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100003_act13_44c5g45.json` | `fca47e22ed13e78c767a7c5db1360cbd` | 404 / 1 / 404 | `p cnf 3813 39045` = 39045 | `c57b867c20958eeea880805e87192438` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100003_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100003_act01_l2none_00c1.json` | 021345 | yes |  |
| {0,3} | `b100003_act03_l2none_00c1.json` | 012345 | no |  |
| {1,2} | `b100003_act12_L1.json` | 012345 | no |  |
| {1,3} | `b100003_act13_44c5g45.json` | 012345 | no |  |
| {2,3} | `b100003_act13_44c5g45.json` | 021345 | yes |  |

Result: **K(S) Certified.**

### 100010  L-QC class 10  `11.1../111.../.11.../1..1../....1./.....1`  (12 cells; pinned colours: 4, 5; |Stab(S)| = 8)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100010_act01_l2none_00c1.json` | `f85e9ae4cc071c386348476ee3f90001` | 19 / 4 / 76 | — | — | one verified cut with EMPTY clause | not needed |
| {0,2} {1,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | T(0,1) (2 nodes) | `b100010_act02_l2none_00c1.json` | `7fd655f9a2e3c1aaeaec0a72501eeffa` | 19 / 4 / 76 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} {1,2} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | L1 (all 54 first words, no conditional words) (55 nodes) | `b100010_act03_L1.json` | `29347b90f6e55696bfb3dad8559c67bf` | 1063 / 4 / 4252 | `p cnf 10044 51950` = 51950 | `e2184eed697491158a76dc38de83bed2` | s UNSATISFIABLE | s VERIFIED |
| {2,3} | | | | | | | | **open** | |

Result: **K(S) Open**: 1 of 4 regions open; K(S | region) is Certified for the regions with a verified certificate above.

### 100011  L-QC class 11  `1.11../111.../.11.../1..1../....1./.....1`  (12 cells; pinned colours: 4, 5; |Stab(S)| = 4)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100011_act01_l2none_00c1.json` | `9bd2a1cac21e02eff1e84aeb84fb92be` | 19 / 2 / 38 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100011_act03_44c5g45.json` | `44fdecf9710efbe4e3266f3127073787` | 168 / 2 / 336 | `p cnf 2892 33416` = 33416 | `885d56605b73352343801bf481dc0ea3` | s UNSATISFIABLE | s VERIFIED |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3) | L1 (all 54 first words, no conditional words) (55 nodes) | `b100011_act12_L1.json` | `1eba0d3ec02582773ccfd904ab685f63` | 992 / 4 / 3968 | `p cnf 10044 53030` = 53030 | `6c96c7d095195185f290f1ff37d3285e` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100011_act13_44c5g45.json` | `46107bcc466a4b382c0916db957dd38a` | 198 / 1 / 198 | `p cnf 2686 32101` = 32101 | `2bf6c0ecfd76de48f4b7abb195f97738` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100011_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100011_act01_l2none_00c1.json` | 021345 | yes |  |
| {0,3} | `b100011_act03_44c5g45.json` | 012345 | no |  |
| {1,2} | `b100011_act12_L1.json` | 012345 | no |  |
| {1,3} | `b100011_act13_44c5g45.json` | 012345 | no |  |
| {2,3} | `b100011_act13_44c5g45.json` | 021345 | yes |  |

Result: **K(S) Certified.**

### 100012  L-QC class 12  `1111../111.../.11.../1..1../....1./.....1`  (13 cells; pinned colours: 4, 5; |Stab(S)| = 2)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100012_act01_l2none_00c1.json` | `6aafed18ec6220bf2636d368053406d2` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {0,2} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | T(0,1) (2 nodes) | `b100012_act02_l2none_00c1.json` | `1c75155b1b9b99e746618d3ce8ee4c49` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100012_act03_44c5g45.json` | `6eccb54a93a34989f5e9a70ea4fe1f07` | 227 / 1 / 227 | `p cnf 2931 33576` = 33576 | `24ae9d9b0832ccc71504dbdfc4c0b8d5` | s UNSATISFIABLE | s VERIFIED |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3) | L1 (all 58 first words, no conditional words) (59 nodes) | `b100012_act12_L1.json` | `d9f2d59dc95be2f75d7c4ac44a2c47dd` | 1131 / 2 / 2262 | `p cnf 11136 57704` = 57704 | `1423b8f94631741d3cf1616773b7ad56` | s UNSATISFIABLE | s VERIFIED |
| {1,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2) | T(0,1) (2 nodes) | `b100012_act13_l2none_00c1.json` | `532902341247de1caa12dfc2468640c7` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1); D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1) | T^{ac}(4,5) (12 nodes) | `b100012_act23_44c5g45.json` | `4d6608dcd0be60c6a5ac7a1ba5c0183c` | 358 / 1 / 358 | `p cnf 3563 37499` = 37499 | `744556181978a9a813833154f5dcac24` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100012_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100012_act02_l2none_00c1.json` | 012345 | no |  |
| {0,3} | `b100012_act03_44c5g45.json` | 012345 | no |  |
| {1,2} | `b100012_act12_L1.json` | 012345 | no |  |
| {1,3} | `b100012_act13_l2none_00c1.json` | 012345 | no |  |
| {2,3} | `b100012_act23_44c5g45.json` | 012345 | no |  |

Result: **K(S) Certified.**

### 100017  L-QC class 17  `111.../11.1../.11.../1..1../....1./.....1`  (12 cells; pinned colours: 4, 5; |Stab(S)| = 8)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| all D (no hypothesis) | none | T°(2,3) (4 nodes) | `b100017_free_22c3x0123.json` | `a9ba31ca78794317ac140a11738c337e` | 359 / 4 / 1436 | `p cnf 1068 10807` = 10807 | `469447594295d0ba72bd0bf01136ca55` | s UNSATISFIABLE | s VERIFIED |
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100017_act01_l2none_00c1.json` | `a8cc3ce0dd9354ec7e8bed5e93dd3321` | 19 / 4 / 76 | — | — | one verified cut with EMPTY clause | not needed |
| {0,2} {0,3} {1,2} {1,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | T(0,1) (2 nodes) | `b100017_act02_l2none_00c1.json` | `e739f11e4c3dc180cae03e7a99525f2e` | 19 / 2 / 38 | — | — | one verified cut with EMPTY clause | not needed |

Result: **K(S) Certified.**

### 100019  L-QC class 19  `1111../11.1../.11.../1..1../....1./.....1`  (13 cells; pinned colours: 4, 5; |Stab(S)| = 2)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100019_act01_l2none_00c1.json` | `b980bb9eacf9657fb95121176ddeb129` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {0,2} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | T(0,1) (2 nodes) | `b100019_act02_l2none_00c1.json` | `60417eb10de60ebf701d610912a9671c` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | T(0,1) (2 nodes) | `b100019_act03_l2none_00c1.json` | `20ddc74e4e338460bfcc3b85d88207cd` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3) | L1 (all 58 first words, no conditional words) (59 nodes) | `b100019_act12_L1.json` | `195b6d25f787f374f0602b5bcb4a439d` | 1121 / 2 / 2242 | `p cnf 11136 59080` = 59080 | `061eebe5333b86cd4d2a8416211d9139` | s UNSATISFIABLE | s VERIFIED |
| {1,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2) | T(0,1) (2 nodes) | `b100019_act13_l2none_00c1.json` | `f01eff1011f2754d8d04ac6eaa36627c` | 20 / 2 / 40 | — | — | one verified cut with EMPTY clause | not needed |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1); D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1) | T^{ac}(4,5) (12 nodes) | `b100019_act23_44c5g45.json` | `0a1516e2f7741f09a318c58df9e0cda0` | 226 / 1 / 226 | `p cnf 2912 33725` = 33725 | `90ee3422e9717a4d3e8991bed6a12032` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100019_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100019_act02_l2none_00c1.json` | 012345 | no |  |
| {0,3} | `b100019_act03_l2none_00c1.json` | 012345 | no |  |
| {1,2} | `b100019_act12_L1.json` | 012345 | no |  |
| {1,3} | `b100019_act13_l2none_00c1.json` | 012345 | no |  |
| {2,3} | `b100019_act23_44c5g45.json` | 012345 | no |  |

Result: **K(S) Certified.**

### 100023  L-QC class 23  `1111../111.../111.../1..1../....1./.....1`  (14 cells; pinned colours: 4, 5; |Stab(S)| = 8)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100023_act01_l2none_00c1.json` | `abc9fe34421d7076081abeabc5230472` | 21 / 4 / 84 | — | — | one verified cut with EMPTY clause | not needed |
| {0,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100023_act03_44c5g45.json` | `583e0c91710999ee301c3b7298d0f6f2` | 209 / 4 / 836 | `p cnf 3345 36362` = 36362 | `b14d6b2f164aa102f4e64a0a694279ed` | s UNSATISFIABLE | s VERIFIED |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3) | L1 (all 62 first words, no conditional words) (63 nodes) | `b100023_act12_L1.json` | `62bed0edebba0312967cb60696b4bd6b` | 1258 / 8 / 10064 | `p cnf 12276 62492` = 62492 | `3ae7e3e7c3dbc6e9dd0fef16ee737083` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2) | T^{ac}(4,5) (12 nodes) | `b100023_act13_44c5g45.json` | `71e544cf1e54930b6e0ef26b760ab73e` | 358 / 2 / 716 | `p cnf 3980 40234` = 40234 | `aec5edafadfe4984d1e96ef451b57d5d` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100023_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100023_act01_l2none_00c1.json` | 021345 | no |  |
| {0,3} | `b100023_act03_44c5g45.json` | 012345 | no |  |
| {1,2} | `b100023_act12_L1.json` | 012345 | no |  |
| {1,3} | `b100023_act13_44c5g45.json` | 012345 | no |  |
| {2,3} | `b100023_act13_44c5g45.json` | 021345 | no |  |

Result: **K(S) Certified.**

### 100053  L-QC class 53  `1111../1111../111.../11.1../....1./.....1`  (16 cells; pinned colours: 4, 5; |Stab(S)| = 16)

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) (2 nodes) | `b100053_act01_l2none_00c1.json` | `ba913402bd8077fd836a2adb1099afb8` | 23 / 8 / 184 | — | — | one verified cut with EMPTY clause | not needed |
| {0,2} {0,3} {1,2} {1,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | L1 (all 70 first words, no conditional words) (71 nodes) | `b100053_act02_L1.json` | `eb4de6a94ee246a3059819e9c432825e` | 1557 / 4 / 6228 | `p cnf 14700 74032` = 74032 | `13520a1c0d8a436c34233edcc7705bfe` | s UNSATISFIABLE | s VERIFIED |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1); D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1) | T^{ac}(4,5) (12 nodes) | `b100053_act23_44c5g45.json` | `be981bb3e35ea4046919d9db94415667` | 75 / 8 / 600 | `p cnf 3118 34951` = 34951 | `ba084dbcd52a98c9d322cf92d4900ff2` | s UNSATISFIABLE | s VERIFIED |

Cover re-derived from the certificate files alone (`rcover3.py`): 6 of 6 pairs of active colours covered.

| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |
|---|---|---|---|---|
| {0,1} | `b100053_act01_l2none_00c1.json` | 012345 | no |  |
| {0,2} | `b100053_act02_L1.json` | 012345 | no |  |
| {0,3} | `b100053_act02_L1.json` | 013245 | no |  |
| {1,2} | `b100053_act02_L1.json` | 102345 | no |  |
| {1,3} | `b100053_act02_L1.json` | 103245 | no |  |
| {2,3} | `b100053_act23_44c5g45.json` | 012345 | no |  |

Result: **K(S) Certified.**

### Engine answers in the open regions of these classes (Evidence)

One row per region and tree family: number of instances (one per orbit of first words under the stabiliser of the region) by answer. For the all-first-words designs the row gives the answer, the seconds and, if FEASIBLE, D (units of λ) and its defect. Regions of the {4,2} classes other than those listed were not run beyond the emptiness check.

| class | region | tree family | instances by answer | seconds (largest) | defect | D |
|---|---|---|---|---|---|---|
| 0 | {1,2} {1,3} {2,3} | L1 | FEASIBLE 1 | 1 | 0.50 | 0.250 0.250 0.250 0.250 . . / 0.250 0.750 . . . . / 0.250 . 0.750 . . . / 0.250 . . 0.750 . . / . . . . 1.000 . / . . . . . 1.000 |
| 0 | {1,2} {1,3} {2,3} | T^c | FEASIBLE 14 | 3 |  |  |
| 0 | {1,2} {1,3} {2,3} | T^pin | FEASIBLE 12, UNKNOWN 2 | 20 |  |  |
| 0 | {1,2} {1,3} {2,3} | L1 with the two words of T° under every diagonal first word | UNKNOWN 1 | 76 |  |  |
| 0 | {1,2} {1,3} {2,3} | T^{ac} | FEASIBLE 13 | 2 |  |  |
| 10 | {2,3} | L1 | FEASIBLE 1 | 0 | 0.33 | 0.167 0.667 . 0.167 . . / 0.667 0.167 0.167 . . . / . 0.167 0.833 . . . / 0.167 . . 0.833 . . / . . . . 1.000 . / . . . . . 1.000 |
| 10 | {2,3} | T^c | FEASIBLE 11 | 2 |  |  |
| 10 | {2,3} | T^{ac} | FEASIBLE 10 | 1 |  |  |
| 10 | {2,3} | T^pin | FEASIBLE 1 | 11 | 0.15 | 0.154 0.769 . 0.077 . . / 0.769 0.154 0.077 . . . / . 0.077 0.923 . . . / 0.077 . . 0.923 . . / . . . . 1.000 . / . . . . . 1.000 |
| 61 | {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | L1 | FEASIBLE 1 | 1 | 0.80 | 0.200 0.200 0.200 0.200 0.200 . / 0.200 0.800 . . . . / 0.200 . 0.800 . . . / 0.200 . . 0.800 . . / 0.200 . . . 0.800 . / . . . . . 1.000 |
| 61 | {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^c | FEASIBLE 11 | 0 |  |  |
| 61 | {1,2} {1,3} {1,4} {2,3} {2,4} {3,4} | T^pin | FEASIBLE 3 | 1 |  |  |
| 2839 | {1,2} {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} {3,4} {3,5} {4,5} | L1 | FEASIBLE 1 | 1 | 1.00 | 0.167 0.167 0.167 0.167 0.167 0.167 / 0.167 0.833 . . . . / 0.167 . 0.833 . . . / 0.167 . . 0.833 . . / 0.167 . . . 0.833 . / 0.167 . . . . 0.833 |
| 2839 | {1,2} {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} {3,4} {3,5} {4,5} | T^c | FEASIBLE 8 | 1 |  |  |
| 2867 | {1,2} | L1 | UNKNOWN 1 | 31 |  |  |
| 2867 | {1,2} | T^{ac} | FEASIBLE 7, UNKNOWN 1 | 12 |  |  |
| 2867 | {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | L1 | UNKNOWN 1 | 32 |  |  |
| 2867 | {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | T^{ac} | FEASIBLE 18, UNKNOWN 3 | 12 |  |  |
| 2867 | {3,4} {3,5} {4,5} | L1 | UNKNOWN 1 | 32 |  |  |
| 2867 | {3,4} {3,5} {4,5} | T^{ac} | FEASIBLE 11, UNKNOWN 3 | 12 |  |  |
| 5103 | {1,2} {1,4} {2,3} {3,4} | L1 | UNKNOWN 1 | 31 |  |  |
| 5103 | {1,2} {1,4} {2,3} {3,4} | T^{ac} | FEASIBLE 18, UNKNOWN 12 | 12 |  |  |
| 5103 | {1,3} | L1 | UNKNOWN 1 | 31 |  |  |
| 5103 | {1,3} | T^{ac} | FEASIBLE 9, UNKNOWN 5 | 12 |  |  |
| 5103 | {1,5} {3,5} | L1 | UNKNOWN 1 | 32 |  |  |
| 5103 | {1,5} {3,5} | T^{ac} | FEASIBLE 15, UNKNOWN 6 | 12 |  |  |
| 5103 | {2,4} | L1 | UNKNOWN 1 | 32 |  |  |
| 5103 | {2,4} | T^{ac} | FEASIBLE 7, UNKNOWN 1 | 12 |  |  |
| 5103 | {2,5} {4,5} | L1 | FEASIBLE 1 | 11 | 0.67 | 0.333 . 0.333 . . 0.333 / . 0.667 . 0.333 . . / . . 0.667 . 0.333 . / . 0.333 . 0.667 . . / 0.333 . . . 0.667 . / 0.333 . . . . 0.667 |
| 5104 | {1,2} {2,3} | L1 | UNKNOWN 1 | 32 |  |  |
| 5104 | {1,3} | L1 | UNKNOWN 1 | 31 |  |  |

Hypothesis-free 4-node trees T°(a,c) on the {4,1,1} classes (one per orbit of first words): class -97996: INFEASIBLE 1; class 0: FEASIBLE 8; class 1: FEASIBLE 12, UNKNOWN 2; class 2: FEASIBLE 19, UNKNOWN 2; class 3: FEASIBLE 14; class 10: FEASIBLE 8, UNKNOWN 3; class 11: FEASIBLE 10, UNKNOWN 4; class 12: FEASIBLE 17, UNKNOWN 4; class 17: FEASIBLE 3, INFEASIBLE 1, UNKNOWN 1; class 19: FEASIBLE 19, UNKNOWN 2; class 23: FEASIBLE 14; class 53: FEASIBLE 8, UNKNOWN 1.

## 5. Word level at the feasible D of instances that stayed FEASIBLE (`rwl3.py`; Evidence, small N)

D = the LP solution made integral (line sum k, N = 6k; "exact" = the LP solution scaled, otherwise the nearest integer matrix in the region). SAT = actual words realising the whole instance exist at this D and N (model brute-force checked: balance, D, requirements, RF and the rule of record inside every node).

| support | region | instance that stayed FEASIBLE | nodes | N | exact | D | word level | seconds | brute force | certified tree of the region at the same D |
|---|---|---|---|---|---|---|---|---|---|---|
| 2004 | act:1,2 | T(3,0) | 14 | 60 | True | 2 2 2 2 2 0 / 2 8 0 0 0 0 / 2 0 8 0 0 0 / 2 0 0 8 0 0 / 2 0 0 0 8 0 / 0 0 0 0 0 10 | SAT | 1.7 | OK |  |
| 2004 | act:1,2 | T*(0,5) | 32 | 48 | True | 1 1 1 1 4 0 / 1 7 0 0 0 0 / 1 0 7 0 0 0 / 1 0 0 7 0 0 / 4 0 0 0 4 0 / 0 0 0 0 0 8 | SAT | 16.9 | OK |  |
| 2004 | act:1,2 | L1 (all 62 first words, no conditional words) | 63 | 60 | True | 2 2 2 2 2 0 / 2 8 0 0 0 0 / 2 0 8 0 0 0 / 2 0 0 8 0 0 / 2 0 0 0 8 0 / 0 0 0 0 0 10 | SAT | 17.2 | OK |  |
| 1055 | act:1,2 | T(2,1) | 14 | 72 | False | 1 3 0 4 4 0 / 3 8 1 0 0 0 / 0 1 11 0 0 0 / 4 0 0 8 0 0 / 4 0 0 0 8 0 / 0 0 0 0 0 12 | UNSAT | 57.5 |  | `b1055_act12_33c5g5.json`: UNSAT (3.1 s) |
| 1055 | act:2,3 | L1 (all 62 first words, no conditional words) | 63 | 60 | True | 2 6 0 1 1 0 / 6 3 1 0 0 0 / 0 1 9 0 0 0 / 1 0 0 9 0 0 / 1 0 0 0 9 0 / 0 0 0 0 0 10 | SAT | 19.1 | OK | `b1055_act23_44c2g5.json`: UNSAT (0.5 s) |
| 1055 | act:3,4 | L1 (all 62 first words, no conditional words) | 63 | 60 | True | 2 6 0 1 1 0 / 6 3 1 0 0 0 / 0 1 9 0 0 0 / 1 0 0 9 0 0 / 1 0 0 0 9 0 / 0 0 0 0 0 10 | SAT | 19.5 | OK | `b1055_act34_22c3g5.json`: UNSAT (0.7 s) |
| 2001 | act:0,3 | T*(0,3) | 32 | 54 | True | 1 1 1 6 0 0 / 1 1 7 0 0 0 / 1 7 1 0 0 0 / 6 0 0 1 1 1 / 0 0 0 1 1 7 / 0 0 0 1 7 1 | SAT | 2.9 | OK | `b2001_act03_11c2.json`: UNSAT (1.2 s) |
| 2001 | act:1,4 | T^c(0,4) | 7 | 30 | True | 1 1 2 1 0 0 / 1 3 1 0 0 0 / 2 1 2 0 0 0 / 1 0 0 2 1 1 / 0 0 0 1 3 1 / 0 0 0 1 1 3 | SAT | 0.1 | OK | `b2001_act14_11c4g4.json`: UNSAT (0.1 s) |

## 6. What is open, what was tried there, what was not done

**Open: the 4-leaf star with centre (2004).** Its cover has two orbits. The orbit {0,x} is empty-handed for a trivial reason
(L1 inside it is INFEASIBLE; D(0,0) ≥ D(x,x) is impossible because D(0,0) = λ − Σ n_i and D(x,x) = λ − n_x). The orbit
{x,y} of two leaves is all of D-space up to the symmetry of the leaves (the two smallest leaves are x and y), and it is open.
Tried there, one instance per orbit of first words under the stabiliser of the region, every first word (a,a)→c with a = 0
(centre rows), a = a leaf, a = 5 (pinned) included:

- every single first word without conditional words; L1 (all 62 first words): FEASIBLE at D(0,0) = 0.2 λ, leaves 0.2 λ each;
- the hand trees T(a,c), 14 orbits: all FEASIBLE (so the plain scan asked for is answered: no hand tree closes the region);
- T^c, T^{ac}, T^pin, 14 orbits each, and the off-diagonal first words with words on A_c: all FEASIBLE;
- T\*(a,c) (all 30 conditional words), 14 orbits: all FEASIBLE (five of them after 55 to 131 s, with checkpoint). A model
  of T\*(a,c) restricts to a model of every tree with first word (a,a)→c and conditional words of the kind (g,g,g)→c3, so no
  tree with one diagonal first word and conditional words of that kind closes the region;
- L1 with the T^pin words, and L1 with the T^c words, under every diagonal first word (213 nodes): UNKNOWN at 200 s each;
- in the sorted sub-region D(1,1) ≥ D(2,2) ≥ D(3,3) ≥ D(4,4) (n_1 ≤ n_2 ≤ n_3 ≤ n_4; all of D-space up to symmetry):
  T^c and T^pin for all 30 first words: all FEASIBLE.

The 128 feasible points found: 37 at the symmetric point D(0,0) = 0.2 λ with four leaves of 0.2 λ; 55 with one heavy leaf
(0.43 to 0.79 λ); 24 with one light leaf and three equal heavy leaves;
12 others. n = λ − D(0,0) ranges from 0.667 λ to 0.988 λ: none lies in n ≤ 0.65 λ, where the star is ref1-dead, so the
answers are consistent with that result. Word-level tests at some of these D are in §5.
Not tried on the star: growth; two first words in one tree other than through the L1 designs; splits by anything but the
order of the leaves (the n-slices were excluded by instruction).

**Open: the classes of §4 not marked Certified.**
- {4,1,1}: class 0 (the 3-leaf star with centre; region {1,2}) and class 10 (region {2,3}). In both, T^{ac}(4,5), the tree
  that closes the other {4,1,1} classes, is FEASIBLE; L1, T^c, T^{ac} for all first words are FEASIBLE; some T^pin trees and
  "L1 with the T° words" are UNKNOWN at 20 s and 75 s (class 0).
- The stars with centre: 3 leaves (class 0), 4 leaves (class 61 = 2004), 5 leaves (class 2839: T^c for all first words FEASIBLE).
- {4,2} (19 classes, no pinned colour): none closed. T^{ac} for every first word was run in 7 regions of 2 classes (2867 and
  5103; cap 12 s): FEASIBLE or UNKNOWN in all. In the other regions only the emptiness check and, in part, L1 were run;
  nothing says that the scan fails there.

**Not done.**
- A complete scan of the {4,2} classes (time: one engine process, about three hours in all): §4 says per region what was run.
- RG inside regions (L-QD's design with join nodes): `rverify.py` does not implement join nodes, so such certificates could
  only have been checked by `dqverify.py`. Not run.
- Growth inside regions (`rgrow3.py` exists and was not needed for the two supports that closed; it was not run on the star).
- L2g inside a region was run in two regions of support 55 only and was UNKNOWN at 300 s (423 nodes) in both; both regions then
  fell to a 7-node tree. A union design is not a substitute for the scan of small trees at these caps.
- The 25-second scan of the hand trees in the regions {1,2} and {2,3} of support 55 was mostly UNKNOWN and was not continued
  after the regions closed; the hand tree T(3,5) is FEASIBLE in region {1,2} (9 conditional nodes active) where T^c(3,5),
  the same first word with the conditional words on A_5, is the certificate.

## 7. What a referee should check

1. **The conditional words of T^c, T^{ac}, T^pin** (§1). They are coverage nodes cov(P, σ, c3) with P = the node (u,v,p),
   σ = (g,g,g), (g,g) ∈ S, and trigger "a row of (u,v,p)-type (g,g,g) exists", which is not the requirement type (a,a,c) of P.
   Check against `DPROOF.md` §1 that this is a legal conditional node also when g = c (the colour p used on its covered row) and
   when g = a. `rverify.py` asserts the node structure before anything else; it does not treat g ∈ {a,c} differently from other g.
2. **Cover "act"** (§1): that leaving the pinned colours out of the comparison is sound (every D has two largest cells among the
   active diagonal cells; Stab(S) preserves the set of active colours; `rcover3.py` asserts both for each support it is run on).
3. **Covers**: redo `rcover3.py` with own code (hypotheses read from the certificate files, H_act computed, every (π, swap)
   that maps S to S tried). For a support closed by ONE hypothesis-free certificate there is nothing to cover.
4. **Certificates**: independent re-run (instance legality, CNF from the definitions, every cut and every image from the
   integer multipliers, CaDiCaL + drat-trim, header = clause count).
5. Nothing in the FEASIBLE / UNKNOWN tables or in §5–§6 is part of a proof.

## 8. Reproduction

```
cd prover/lanes/LQR
python3 rscan3.py IDX REGION CAP [fam=diag|gc|gac|pin1|pin|full|off|offgc|L1|L2g] [firsts=..] [xh=..] [sym] [first] [export] [resume]
        # IDX: 1055 (sample 55), 2001 (J3+J3+(0,3),(3,0)), 2004 (star), 100000 + class number of L-QC's residue
        # REGION: act:d,c2 | diag:d,c2 | ord:wxyz | free
python3 rgrow3.py IDX REGION 'ab>c'|L1 TL [resume]        # growth from a first word, or from L1
python3 rvq3.py                                          # rverify.py on every certificate named in the scan log
python3 rcover3.py IDX ...                               # cover from the certificate files alone
python3 rwl3.py TAG KMAX TMO                             # word level at the feasible D of a FEASIBLE instance
python3 rkill3.py 5 4 10 1                               # kill test of the new tree families on the split family
python3 rfinal3.py                                       # this file
```

Engine `dq.py` (md5 7277530c5457d4c9295cacc43081402a), verifier `rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6), both unchanged
since round 1. Logs of round 3 are copied to `logs/` (`scan3.jsonl`, `class3.jsonl`, `rv.jsonl`, `rwl3.jsonl`, `rkill3.jsonl`,
`rval.jsonl`, `xv.log`, `queue3.log`). L-QT's triangle-rule engine was not used.
