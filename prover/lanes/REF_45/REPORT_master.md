# REF_45, follow-up: the master formula of forcing class (a) (saved by the lead, 28 Nov 2026, 23:15 UTC)

## Lead notes
- Verdict taken into the ledger: the 355 cubes and the 179 listed supports exhaust forcing class (a); shown by a direct enumeration without a SAT solver (0 counterexamples among 1,442,946,456 admissible supports containing a base permutation) and by SAT masters with DRAT proofs. The three batches that certify the 355 cubes are now re-certified by a referee's own encoder.
- Precision for the paper and for the formalization: 12,831,766 forcing class (a) classes are excluded for ANY pair (2-covering, no rule of record); 73 need the rule of record; 179 by 4-word instances without the rule.

---

# REF_45, follow-up report: the master formula of forcing class (a)

**Verdict: the exhaustion holds, by two independent methods, and nothing fails to match.** The 355 cubes together with the 179 listed supports cover every forcing, non-sc, total-support pattern that misses a diagonal cell. My direct enumeration (no SAT solver) finds 0 counterexamples and reproduces REF_44's 12,832,018 classes exactly. My SAT masters are UNSAT and DRAT VERIFIED.

Everything is in `/home/user/erdos811-workspace/prover/lanes/REF_45/` (`OWN.md`, Part B). I wrote only there, ran only copies of other lanes' scripts, and committed nothing.

## 1. What the master formula asserts

I wrote the statement before reading `qa.py`, `qa_verify.py` and `REF_24/ref_cube.py` (`OWN.md` §B0).

- **Claim.** For every support S that is admissible (ADM), some group element h makes h(S) match one of the 355 cubes or equal one of the 179 listed supports.
- **Group.** Order 1440: one colour permutation applied to all words, with or without the exchange of u and v. On cells, (x,y) goes to (px,py) or (py,px). This is the same convention as the kill tables.
- **Matching.** S matches a cube (pos, neg) when pos lies inside S and neg is disjoint from S. Cubes are matched **up to the group**: every distinct image is blocked. Listed supports likewise.
- **Encoding of ADM** (1,492 variables, 5,771 clauses):
  - total support: for each of the 36 cells a witness permutation matrix inside S through that cell;
  - S not empty;
  - non-sc: 20 clauses, one per mask;
  - a diagonal cell missing: one clause;
  - forcing: 160 auxiliary variables, one per permutation of type (3,3) or (6), and one clause requiring one of them.
- **Blocking clauses.** 728,910 in all: 501,840 distinct cube images and 227,070 distinct images of listed supports.
- **Why UNSAT gives exhaustion.** A model is exactly an admissible S outside every image. I tested the ADM encoding against the definitions on 6,000 supports (2,589 admissible): SAT iff admissible, 0 disagreements.
- **Symmetry reduction.** ADM and the blocked set are invariant under the group, and every forcing S has an image containing (012)(345) or (012345). So it is enough to refute the formula with the six cells of one of these fixed as unit clauses.

## 2. The formula, rebuilt and refuted

**SAT route.**
- My generator in the lane's layout gives `p cnf 1492 734681`, md5 d15e1cc43b9ae597b0217785fd5308c2. This equals the lane's record byte for byte.
- My two reduced masters (the same clauses plus the 6 unit clauses) are both `p cnf 1492 734687`:

| Base | md5 | CaDiCaL | drat-trim |
|---|---|---|---|
| (012)(345) | 1de5269f… | UNSAT, 2.4 s | VERIFIED, 39.8 s |
| (012345) | bf4ea7d7… | UNSAT, 2.3 s | VERIFIED, 41.2 s |

- Vacuity controls: SAT without the listed supports, and SAT without the cubes, for both bases.
- REF_24's two reduced masters, regenerated from a copy of its script, reproduce its recorded md5s (1520ff1a…, 28c0e033…). Their blocking set equals mine.
- I did not DRAT-check the unreduced master. The lane's record for it (`results_uni.jsonl` l.4) still says "timeout".

**Enumeration route (`r45_enum.c`, no SAT solver).** It tests every support containing each base permutation, 2^30 per base, against the definitions and against all cube and listed images directly.

| Base | Admissible | In a cube image | Equal to a listed image | Counterexamples |
|---|---|---|---|---|
| (012)(345) | 721,505,964 | 721,505,415 | 549 | 0 |
| (012345) | 721,440,492 | 721,438,704 | 1,788 | 0 |

- **Class count.** From the stabiliser of each support and the number of base-type permutations inside it: 9,802,652 classes containing a (3,3) permutation plus 3,029,366 with a 6-cycle and none of type (3,3). Total 12,832,018, equal to REF_44's Burnside figure by a third method.
- **Labelled count.** 18,235,888,590 admissible supports.
- **Listed.** 27 + 152 = 179 classes, 227,070 labelled images, and all 179 supports are hit.
- **Self-test.** The fast total-support and stabiliser routines agree with the definitional ones on 3,000,000 and 575,179 supports per base, 0 mismatches.

## 3. The 355 cubes

- **Which batches.** `LQH/results_uni.jsonl` lines 1–3: 85 off-diagonal level 1, 235 diagonal level 1, 35 diagonal level 2. They are not among the 261 I did before.
- **REF_24's coverage.** REF_24 refuted the 355 in memory with its own rebuild (`REF_24/REPORT.md` l.101) and did not DRAT-check them. Lines 1–3 were the lane's own runs until now.
- **Re-certified here.** My encoder on the cube engine's cut pool (3,383 + 3,676 cuts, validity conditions asserted for all 7,059) gives the lane's md5 for all three batches. Header equals clause count; CaDiCaL UNSAT; drat-trim VERIFIED.
- **Controls** (`cube_ctrl.json`, `sem_cube.json`):
  - Every cube contains the positive literal of its standard cell, and each becomes SAT when that literal is dropped.
  - 346 of 355 are minimal.
  - No level-2 cube is refuted without the rule.
  - None of the 47,381 sc total-support patterns matches a cube, and the cube pool is SAT on all 65,992 sc instances.
  - Word level: 347 cubes, one random matching support each, 694 instances at N = 12 to 30, all UNSAT. For 8 cubes I found no small realisable support.
  - Semantic test of the cube pool on real words: 1,892,063 active cut clauses, 0 violated.
- **The 179 listed supports.** All are admissible, lie in 179 distinct classes, have no image inside a cube, and equal the set in `REF_24/af_rows.json`. I did not re-check their S2 certificates (REF_43, REF_44).

## 4. What a cube proves for sample families

- **Level-1 cube (320 of them, unit ¬m).** No generic 2-covering family of balanced words on a probability space has any pair whose support matches an image of the cube. The rule of record is not used.
- **Level-2 cube (35, unit m).** The same for pairs (u,v) with "(u,s) and (v,s) are sc or have agr ≥ agr(u,v)", in particular for the pair of record. Covering depth is still 2.
- **Listed supports.** Closed by 4-word instances: 3-covering, no rule.
- **How much rests on the rule.** I re-ran the enumeration with the level-1 cubes only:

| Covered by | Classes |
|---|---|
| Level-1 cubes (unconditional) | 12,831,766 |
| Level-2 cubes only (pair of record) | 73 |
| Listed (unconditional, 3-covering) | 179 |
| Total | 12,832,018 |

## Does not match

Nothing fails. One wording point: `STATUS_FOR_REVIEW.md` l.138 says "about 12.6M classes"; the exact number is 12,832,018.

