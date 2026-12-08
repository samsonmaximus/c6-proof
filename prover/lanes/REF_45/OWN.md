# REF_45 OWN notes: referee of the 737,103 table kills of class (a), non-forcing

Started 28 Nov 2026, 22:30 UTC. All paths under /home/user/erdos811-workspace/prover/lanes/.

## 0. My statement of a kill, written before reading the lane's verifier (from QPROOF §1-§6 and BRIDGE §1, §4)

Setting: (Ω, μ) probability space, words = measurable maps Ω → [6], balanced (each colour has mass λ = 1/6).
For a tuple P of words, ν_P = joint type measure on [6]^|P|. J generic = for any three words p,q,s of J no cells
(a,f) ∈ supp D_ps, (b,c) ∈ supp D_pq, (d,e) ∈ supp D_qs with six distinct colours. d-covering as in BRIDGE §1.

**Configuration S1/M1 (3 words).** u, v, s ∈ J with (a,b,c) a present type of (u,v,s). Boolean variables and their
intended ("true") values:
 S(x,y) = [D_uv(x,y) > 0], P(x,z) = [D_us(x,z) > 0], Q(y,z) = [D_vs(y,z) > 0], A(τ) = [ν_(u,v,s)(τ) > 0] (216),
 m = "rule of record assumed", G_us = [agr(u,s) ≥ agr(u,v)], G_vs likewise, sel_us,n = [supp D_us ⊆ mask n] (20), sel_vs,n.
Clauses, each satisfied by the true assignment:
 (LINK) A(τ) → S(τ0,τ1), A(τ) → P(τ0,τ2), A(τ) → Q(τ1,τ2)     (a marginal of a present type is present)
 (REQ) S(a,b) → P(a,c), S(a,b) → Q(b,c)  [in fact (a,b,c) present]; these are needed because the configuration is
       "the type (a,b,c) is present"; if S(a,b) is false the configuration does not exist.
 (RF)  for the 720 orderings (a,b,c,d,e,f): ¬S(b,c) ∨ ¬P(a,f) ∨ ¬Q(d,e)   (i=u, j=v, l=s; one cell per pair, six
       distinct colours; the condition is symmetric in the three words, so one triple of roles is all of genericity)
 (MIN) ¬m ∨ G_p ∨ ⋁_n sel_p,n for p ∈ {us, vs};  sel_p,n → ¬q_p(x,y) for (x,y) ∉ mask n.
 (CUT) for integer vectors (y, z, w): y_i[c] (i ∈ {u,v,s}) with Σ y = 0; z_0 ≥ 0 on the requirement (a,b,c);
       z_xy ≥ 0 on the requirement {u:x, v:y}; w_p ≥ 0 on the fact agr(p) − agr(u,v) ≥ 0; Σ z > 0.
       g(τ) = Σ_i y_i[τ_i] + z_0[τ=(a,b,c)] + z_{τ0τ1} + Σ_p w_p([τ_p1 = τ_p2] − [τ_0 = τ_1]).
       clause: ⋁_{g(τ)>0} A(τ) ∨ (¬S(a,b) if z_0 > 0) ∨ ⋁_{z_xy>0} ¬S(x,y) ∨ ⋁_{w_p>0} ¬G_p.
       Proof with real masses: Σ_τ ν(τ) g(τ) = λ Σy + z_0 ν(a,b,c) + Σ z_xy D_uv(x,y) + Σ_p w_p (agr(p) − agr(u,v)).
       First term 0. If all guards are true: every z-term with z > 0 is z·(positive mass), at least one exists,
       the w-terms are ≥ 0. So the sum is > 0, some τ with g(τ) > 0 has ν(τ) > 0. No integrality of μ, no N.
       (λ cancels because Σy = 0; nothing else is inhomogeneous.)
**Configuration S2/M2 (4 words).** u, v, s1, s2 with (a,b,c1,c2) present. Five further pair supports, A_U for the four
triples U and for the 4-set; LINK from A_U to the pairs inside U (and from the 4-set to triples, optional);
RF on the four triples; MIN on the five pairs other than (u,v); cuts on any scope U (a triple or the 4-set), with
requirements restricted to U and facts for pairs inside U, the fact being usable only if u, v ∈ U
(agr(u,v) must be expressible on U).

**What "F_std ∧ [S := I] ∧ (±m) UNSAT" proves.** Let J be a family of balanced words, generic, and let u, v ∈ J with
supp D_uv = I and s ∈ J (s1, s2 ∈ J) with the standard type present. Level S: nothing else. Level M: every pair of
words of the configuration other than (u,v) is sc or has agr ≥ agr(u,v). Then the true assignment satisfies every
clause, contradiction. Existence of s: 2-covering applied to P = (u,v), σ = standard cell ∈ I, colour 2 (resp. 1);
of (s1,s2): 2-covering then 3-covering (σ' = (a,b,c1) present in (u,v,s1)). So:

> a refuted image I (standard cell ∈ I!) proves: no generic 3-covering family J of balanced words on a probability
> space has a pair (u,v) with supp D_uv = I [level S], resp. such a pair with "every two words of J are sc or have
> agr ≥ agr(u,v)" [level M].

The condition "standard cell ∈ I" is necessary: otherwise there is nothing to cover. It must hold for every image
and my program checks it. (For the 3-word F_std it is built into the guards; for the 4-word one I check it.)

**Batch.** CNF_batch = F_std + unit(±m) + (t_1 ∨ … ∨ t_B) + {t_i → 36 literals of I_i}. A model of F_std ∧ I_i ∧ ±m
extends to a model of the batch (t_i true, the other t false). So batch UNSAT ⟺ every I_i refuted.

**From I to its class.** G = S_6 (one renaming applied to all words) × {id, exchange u ↔ v}, |G| = 1440. h ∈ G maps a
generic 3-covering balanced family to one, preserves sc and agr (hence the rule of record), and maps supp D_uv = S to
h(S). So "no family has a pair with support I" holds for every member of the G-orbit of I. Therefore a batch kills the
G-classes of its images; I count kills as the set of canonical forms of the images (my own canonical form), matched
against the canonical forms of the list entries. Nothing in this step uses which element h the lane chose.

## 1. Files of record (read after section 0 was written)

- `LQH/results_uni.jsonl`: 265 lines; lines 1-4 are the forcing class (af) cube batches and master (not my object);
  lines 5-265 are the 261 batch records: 1 M1 (line 5, 66 kills), 9 M2 (lines 7-15: 8 diag = 1,116, 1 off = 6),
  28 S1 off (line 6 and lines 16-42), 223 S1 diag (lines 43-265).
  **The 28 S1-off records cover the 69,909 kills TWICE**: 24 records of <= 3,000 (lines 6, 20-42) and 4 records of
  <= 20,000 (lines 16-19). QPROOF section 7.1 says "28 (of 3,000)". The sum of the `kills` fields of the 261 records is
  807,012, not 737,103; the number of distinct kills is 737,103 (section 3 below).
- Tables: `LQH/supports.bin` (825,287 x uint64, md5 a2127604914d0e214eb595c3269606eb), `uni2_state/status_nfd.npy`
  (1 = S1 735,915; 2 = M1 66; 3 = left 1,176; -1 = 88,130 not class (a)), `uni2_state/cell_nfd.npy` (36a+6b+c),
  `uni4_state/status_r3.npy` (4 = M2 1,122; 5 = left 54), `uni4_state/row_r3.npy` (216a+36b+6c1+c2),
  `uni2_state/engine.pkl` (2,769 + 3,353 integer cuts, 57 integers each), `uni4_state/engine4.pkl` (4,387 + 6,605 cuts).
- Convention of the tables (from `uni2.py`/`uni4.py` headers): the standard image of a pointed support is the MINIMAL
  image (as a 36-bit integer) over all maps to standard position (12 / 48 maps at 3 words, 8 / 24 at 4 words).
- There is NO S2 batch (4 words, -m) among the records. Level S2 is mentioned in QPROOF section 4 and section 7.1
  ("S1 + S2 alone kill all but 74") but is not certified by any batch; the 1,122 are certified at M2 (+m) only.

## 2. Own encoder
`r45lib.py` (no lane import). `Std3`, `Std4` build F_std from the integer cuts with the checks sum y = 0, z >= 0,
w >= 0, sum z > 0, (4 words) z_cell = 0 and w = 0 unless u, v are in the scope. Variable numbering and clause order
follow the lane's file so that the md5 can be compared. `r45_batches.py` = resumable driver.

## 3. Results (28 Nov 2026, 22:33-22:55 UTC)

### 3.1 Batches (task 2) — `batches.jsonl`, one record per record of the lane (key `line` = line of results_uni.jsonl)
- 261 of 261 regenerated with `r45lib.py`; **md5 of my CNF = md5 recorded by the lane in all 261** (byte-identical
  regeneration; the lane stores no CNF, only the md5). Header = number of clause lines in all 261.
- CaDiCaL (`--no-binary -q`, DRAT) on my file: 261 x `s UNSATISFIABLE`; drat-trim: 261 x `s VERIFIED`.
  Solver time 473.5 s, checker time 634.3 s in total; largest: line 16 (20,000 kills) 54.3 s + 98.7 s.
- Validity conditions asserted for all 17,114 cut vectors (2,769 + 3,353 + 4,387 + 6,605): sum y = 0, z >= 0, w >= 0,
  sum z > 0; 4-word: cell multipliers and w are 0 unless u, v (and the pair) are in the scope. Python integers.
- Every image contains its standard cell (asserted in `batch_cnf`, 807,012 times).

### 3.2 Count (task 3) — `r45_count.py`, `count.out`, `count.json`, `killed_refereed.npy`
- List: 825,287 entries, pairwise different orbits (my canonical form), all with total support, none forcing, 72 sc;
  non-sc with a diagonal cell missing: **737,157**; non-sc full diagonal: 88,058.
- Classes with an image in a refereed batch: **737,103**, all in the 737,157; by table S1 diag 666,006, S1 off 69,909,
  M1 66, M2 diag 1,116, M2 off 6; no class in two tables.
- Not killed: **54** = the 54 masks of `LQH/residue_final.json` = `status_r3 == 5`.
- Identity with the closing certificates (`residue54_identity.json`): residue indices 3, 22, 45 have L-QD files
  (`LQD/certs/starlem_12_123_both_hand_vcol.json`, `starlem_15_1234_d_hand_vcol.json` + `starlem_51_1234_c2_hand_vcol.json`,
  `starlem_12_12345_both_hand_vcol.json`); the other 51 have `LQR/certs/r<index>_*` files (280 files); in every file the
  field S is in the orbit of the residual support with that index. The index sets of RPROOF_lists.json
  (res_done 27 + n2_done 20), round 2 (4, 10, 19, 8) and L-QD (3, 22, 45) partition 0..53.
  I did NOT check that the files of one index form a complete closure (that is REF_28/29/32/33).

### 3.3 Controls (task 4)
- (a1) `r45_ctrl_a.py`, `ctrl_a.json`: 47,381 sc total-support patterns (own enumeration); those containing the standard
  cell: 16,540 (off) and 16,456 (diag); each is SAT with F_std for the 3-word and the 4-word instance, with +m and -m:
  8 x all SAT, 0 refuted. (Split family F_B: generic, d-covering, all pairs sc; so none may be refuted.)
- (a2) same script: 96 balanced families of `LQB/data/models` with >= 3 words (15 files have 2 words, 4 are not
  balanced, 1 has no words), each generic by my own check. Realised pointings moved to standard position:
  3-word: 88,272 with -m, 51,912 with +m (rule holds for (u,s), (v,s)); 4-word: 37,652 with -m, 17,606 with +m
  (rule holds for the five pairs). 0 refuted.
- semantic test `r45_sem.py`, `sem.json`: 2,796 tuples of real words in standard position (1,484 triples, 1,312
  quadruples), true assignment against every non-RF clause of F_std: 0 violated clauses; 2,956,621 evaluations of cut
  clauses with all guards true; RF clause set = brute-force hexagon search on all 2,796.
- (b) `r45_ctrl_b.py`, `ctrl_b.json`: 10 batches (lines 5, 15, 14, 7, 6, 33, 42, 43, 150, 264), one support each: with
  all cuts UNSAT; without the cut clauses active for its image (339 to 1,958 clauses) SAT; without any cut SAT;
  the batch CNF without those clauses: `s SATISFIABLE` in all 10 (the true t is the chosen support in 5 of them).
- (c) `r45_wl.py`, `r45_ctrl_c.py`, `ctrl_c.json`: own word-level encoder (words as one-hot variables, no cuts).
  8 killed supports (1 S1 off, 2 S1 diag, 2 M1, 1 M2 off, 2 M2 diag), pointing of record, N = 12, 18, 24
  (18, 24, 30 for two of them): 24 instances UNSAT; the same without hexagon clauses SAT (support realisable).
  M1 kills without the rule: SAT (rule is used). M2 kills without the rule: UNSAT for list entries 1456 and 52, SAT for 103.
  N = 6 brute force (`r45_extra.py` iv): list entry 4 (4-cycle + 2 fixed points, S1 kill at (0,0;1)): 0 of the 120
  words s with s(x) = 1 is hexagon-free with (u,v).
  Not killed: residue 0: 43 of 45 3-word pointings and 72 of 80 4-word pointings SAT at N = 12 and 18; (4,4;5),
  (5,5;4) and the eight rows on them UNSAT at N = 12, 18, 24 but **SAT at N = 30** (model brute-force checked,
  `ctrl_c2.json`); type level SAT. So the small-N UNSAT is a multiplicity effect and the N-free tables are right not
  to kill there. Pure star (residue 45, needs N >= 30): 7 pointings tried, all SAT at N = 30 and 36.
  sc list entry (identity): all 30 + 60 pointings SAT at N = 12, 18.
- (c3) `r45_ctrl_c3.py`, `ctrl_c3.json`: pseudo-random sample of the tables at word level, pointing of record, supports
  with <= 18 cells realisable at some N0 in {12, 18, 24}, instances at N0 and N0 + 6: 120 S1 off, 120 S1 diag,
  33 M1 (the other 33 M1 kills are not realisable at N <= 24), 4 M2 off, 120 M2 diag = 397 supports, 794 instances,
  all UNSAT.
- (d) `r45_ctrl_d.py`: the 54 residual supports, all pointings, pools of record: 3,345 3-word (+m) and 5,660 4-word
  (+m) instances, all SAT. Agrees with the lane's tables.

### 3.4 Extra (`r45_extra.py`, `extra.json`)
- (i) Rule of record at the pointing of record: M1: 66 of 66 are SAT with -m. M2: 3 of 6 (off) and 1,074 of 1,116
  (diag) are ALSO refuted with -m by the same F_std (level S2 at the same row). My own two -m batches:
  `p cnf 2450 19447` md5 3cd85506569ea8511a315b7416dd3e7c and `p cnf 3521 60221` md5 6fe0030be0a62a2cbddeb05ef2cd722e,
  both UNSAT and DRAT VERIFIED (unrefereed). So with the pools of record 111 = 66 + 3 + 42 kills need the rule at
  the pointing of record; the lane's records certify all 1,188 with +m only.
- (ii) S1 batches lines 6, 43, 200 with all clauses mentioning m, G, sel removed (864 / 1,047 clauses): UNSAT, VERIFIED.
- (iii) cuts_md5 reproduced: off f460f2d11f4912874ac98a90d8667cb3, diag e13fc4ceb65beed17740a577a643fe21.

## 4. Discrepancies found (none affects a kill)
1. `LQH/QPROOF.md` l.205: "69,909 | 28 (of 3,000)". The 28 records are 24 of <= 3,000 (results_uni.jsonl l.6, 20-42)
   plus 4 of <= 20,000 (l.16-19): the off table is certified twice. 257 records suffice; the `kills` fields of the 261
   sum to 807,012.
2. `LQH/QPROOF.md` l.82-89 (level S2) and l.197 ("S1 + S2 alone kill all but 74"): no S2 batch exists in
   results_uni.jsonl; that sentence rests on the in-process table `uni4_state/s2_nfd.npy`. The certificates of record
   for the 1,122 are M2 (+m). See 3.4 (i) for what -m gives at the rows of record.
3. `REF_24/REPORT.md` l.46 and l.110: the 3-word cut pools tested there (3,383 + 3,676) are those of
   `LQH/qa_state/state_a*.pkl` (cube engine), not the pools of record of the tables (`uni2_state/engine.pkl`,
   2,769 + 3,353). The 4-word pools are the same (4,387 + 6,605). My tests in 3.3 are on the pools of record.
4. The unified4-batch records (results_uni.jsonl l.7-15) have no `cuts_md5` field. The CNF md5 pins the pool anyway.
5. `LQH/univerify.py` l.110 and `univerify4.py` l.106 append to `LQH/results_uni.jsonl` on every run (not run by me).
6. `STATUS_FOR_REVIEW.md` l.139 "excluded by one- and two-word lemmas" does not say that 1,188 of the 737,103 kills
   (66 M1 + 1,122 M2) are statements about the pair of record only.

## 5. Not checked
Completeness of the list (REF_43, REF_44). Completeness of the closures of the 54. How the cuts were found.
A search over whole covering families at word level (only the 3/4-word configuration every such family must contain).
The lane's verifier scripts were read after my statement was written and were not run.

---

# PART B (follow-up task of the lead, 28 Nov 2026, 22:56 UTC): the master formula of FORCING class (a)

## B0. My statement, written before reading `qa.py`, `qa_verify.py`, `REF_24/ref_cube.py`

Objects. A support S = set of cells of [6]x[6]. G = S_6 (one renaming of colours for all words) x {id, exchange of
u and v}, |G| = 1440, acting on cells by (x,y) -> (p x, p y) or (p y, p x).
 ADM(S): (TS) every cell of S lies on a permutation contained in S, and S is not empty;
         (NSC) S is contained in none of the 20 masks; (A) some cell (a,a) is not in S;
         (F) S contains a permutation of cycle type (3,3) or (6).
 All four are G-invariant ((F): conjugation and inversion preserve the cycle type).
A cube c = (pos, neg), disjoint sets of cells; S matches c iff pos is inside S and neg is disjoint from S.
Stored: 355 cubes with (standard cell, level), and 179 supports R_j.
Master claim:  for every S with ADM(S) there is h in G with [ h(S) matches one of the 355 cubes ] or
               [ h(S) = R_j for some j ].
As a formula over the 36 Boolean variables S(x,y) (plus auxiliaries for TS and F):
   ADM  and  for all h, all cubes c: not (S matches h(c))  and  for all h, j: S != h(R_j)       is UNSAT.
A cube is matched UP TO THE GROUP (all 1440 images are blocked), a listed support likewise.
Why UNSAT gives the exhaustion: a model would be an admissible S outside every image; conversely, if the claim
failed for S, S would be a model (the auxiliaries can be set truthfully).
Reduction by symmetry (sound because ADM and the blocked set are G-invariant): every S with (F) has an image
containing P33 = (0 1 2)(3 4 5) or P6 = (0 1 2 3 4 5) as cell sets, so it is enough to refute the formula with the
six cells of P33, resp. of P6, as unit clauses (TS and F are then: F true; TS still needed).
What the claim is used for: each cube c of level 1 (resp. 2) is certified by F_std and c and -m (resp. +m) UNSAT;
then every S matching c contains the standard cell (otherwise s := u is a model: the cube must force the cell) and
its standard pointing is refuted; so no generic 2-covering family has a pair with supp D_uv = S [level 1], resp.
such a pair obeying "(u,s), (v,s) sc or agr >= agr(u,v)" [level 2].  The 179 are closed by S2 instances
(3-covering, no rule; REF_43's re-certification, REF_44).
Independent method planned: enumerate every S containing P33 or P6 (2 x 2^30 labelled supports), test ADM directly
and test S against all images of the cubes and of the 179, in C; no SAT solver.

## B1. Files of record (read after B0)
- `LQH/qa.py` (engine: master loop, cube extraction), `LQH/qa_verify.py` (cube batches and master CNF),
  `LQH/qa_state/state_af.pkl` (355 cubes = (standard cell, level, signed S-literals); R = 179 masks; cut pool
  3,383 + 3,676), `LQH/results_uni.jsonl` lines 1-3 (cube batches) and 4 (master: UNSAT, drat-trim "timeout"),
  `REF_24/ref_cube.py` (own F_std rebuild, cubes refuted in memory WITHOUT DRAT; two reduced masters with DRAT).
- Encoding of the lane's master (1,492 variables, 734,681 clauses): S(x,y) = 1+6x+y; for each of the 36 cells a
  witness matrix X (36 variables): [cell -> one X per row], [at most one X per column], [X inside S], [cell -> X(cell)];
  S not empty; 20 non-sc clauses (the cells outside each mask); one clause "some diagonal cell absent"; 160 variables
  f_p (p of type (3,3) or (6)) with f_p -> cells of p and the clause OR f_p; then one clause per DISTINCT image under
  the 1440 group elements of each cube (the negation of the image) and of each listed support (36 literals).
  5,771 ADM clauses + 728,910 blocking clauses (501,840 cube images, 227,070 listed images).
- Cubes are matched up to the group, listed supports up to the group.

## B2. Results (28 Nov 2026, 22:58-23:14 UTC)
1. **Cube batches** (`r45_master.py cubes`, `cubes_batches.json`): my encoder (Std3 on the cube pool; validity of all
   7,059 cuts asserted) gives the lane's md5 for all three (b5c59ce9..., b6172b50..., 716854f0...); header = clause
   count; CaDiCaL UNSAT; drat-trim VERIFIED. 85 off level 1 (-m), 235 diag level 1 (-m), 35 diag level 2 (+m).
   Every cube contains the positive literal of its standard cell.
2. **Master, SAT** (`r45_master.py master`, `master.json`): my generator in the lane's layout gives
   `p cnf 1492 734681`, md5 d15e1cc43b9ae597b0217785fd5308c2 = the lane's record (byte-identical).
   Reduced masters = the same clauses + 6 unit clauses (cells of P33, resp. P6), blocking clauses sorted:
   P33: `p cnf 1492 734687`, md5 1de5269f49fa68edbc72eed0e2324c4d, UNSAT 2.4 s, drat-trim VERIFIED 39.8 s;
   P6:  `p cnf 1492 734687`, md5 bf4ea7d7740cd91f1dc711796c551ee0, UNSAT 2.3 s, drat-trim VERIFIED 41.2 s.
   Vacuity: without the listed images SAT, without the cube images SAT (both bases).
   ADM encoding test (`master_extra.json`): 6,000 supports (2,589 admissible by the definitions): ADM + S is SAT iff
   admissible, 0 disagreements. REF_24's two reduced masters regenerated from a COPY of its script: md5 1520ff1a...,
   28c0e033... as recorded; their blocking set equals mine.
3. **Master, enumeration without SAT** (`r45_enum.c`, `enum_33.out`, `enum_6.out`, `r45_enum_sum.py`, `enum_sum.json`):
   self-test of the fast routines against the definitions: total support 3,000,000 supports, stabiliser 575,179
   supports (about 220,000 with non-trivial stabiliser), 0 mismatches, for each base.
   | base | supports | diagonal cell missing | + total support | admissible | in a cube image | = listed image | counterexamples |
   | P33 | 2^30 | 1,056,964,608 | 721,506,384 | 721,505,964 | 721,505,415 | 549 | 0 |
   | P6  | 2^30 | 1,056,964,608 | 721,440,976 | 721,440,492 | 721,438,704 | 1,788 | 0 |
   Orbit count from (number of permutations of the type inside S, |Stab(S)|): classes containing a (3,3) permutation
   9,802,652; classes with a 6-cycle and no (3,3) permutation 3,029,366; total **12,832,018** = REF_44's Burnside
   number. Labelled admissible supports 18,235,888,590. Listed: 27 + 152 = 179 classes, 227,070 labelled.
4. **Level-1 cubes only** (`enum_33_L1.out`, `enum_6_L1.out`): 320 cubes, 452,880 images. Admissible supports in no
   level-1 image and not listed: 153 + 804 labelled supersets = **73 classes**. So 12,831,766 classes are in level-1
   cubes (no rule), 73 only in level-2 cubes (rule of record), 179 listed.
5. **Controls** (`r45_cube_ctrl.py`, `cube_ctrl.json`; `r45_sem_cube.py`, `sem_cube.json`):
   no sc total-support pattern (47,381) matches a cube; the cube pool's F_std is SAT on all 65,992 instances
   (sc patterns with the standard cell, +m and -m); 355 cubes refuted in memory, each is SAT when the literal of the
   standard cell is dropped; 346 of 355 are minimal; no level-2 cube is refuted with -m; the 179 listed supports are
   admissible, in 179 classes, none has an image in a cube, same set as `REF_24/af_rows.json`;
   word level: for 347 cubes one random total-support support matching the cube (<= 18 cells, realisable at
   N0 <= 24), standard pointing, N0 and N0 + 6: 694 instances UNSAT (8 cubes: no small support found);
   semantic test of the cube pool on real words: 1,981 triples, 1,892,063 active cut clauses, 0 violated.

## B3. Does not match / remarks
- Nothing fails. `STATUS_FOR_REVIEW.md` l.138 "about 12.6M classes": exact number 12,832,018.
- REF_24 did not DRAT-check the cube batches (REF_24/REPORT.md l.101: in-memory refutation by `ref_cube.py cubes`);
  `results_uni.jsonl` l.1-3 were the lane's own runs until now.
- `results_uni.jsonl` l.4 (unreduced master) has check "timeout"; I did not DRAT-check the unreduced file either
  (reduced files only; the reduction argument is in B0).
- Not checked here: the S2 certificates of the 179 (REF_43, REF_44).
