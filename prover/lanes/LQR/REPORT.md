# L-QR: the residual class (a) supports, by region covers and coupled trees. Final report, 28 Nov 2026

## Lead notes (28 Nov, 05:20 UTC)
- **Status: certified by the lane, unrefereed** (referee REF_32 launched). Proof document: `RPROOF.md`.
- **Result:** 27 of the 30 residual class (a) supports certified dead for all N. **Open: #4, #10 (two of its regions), #19.** In addition 20 of the 21 supports that L-QH killed by nested lemmas are re-certified with the coupled method; **#8** is not (one region capped), so #8 still rests on L-QH's unrefereed nested-lemma certificate.
- **Lead check (independent of the lane's verifier):** REF_29's referee verifier `r29_verify.py` accepts the certificates `r15_diag_23_hand`, `r18_sum_45_hand` and `r16_diag_grow_10_out` (every stored cut and listed image recomputed from integers); CaDiCaL UNSATISFIABLE and drat-trim VERIFIED on its CNFs (`p cnf 1278 11371`, `p cnf 2678 25889`, `p cnf 20091 213340`). The last two certificates carry no hypothesis on D and are, by the lane's account, the whole proof for supports #18 and #16. The lead did not check the region covers or any other certificate.
- **Caveats stated by the lane, kept attached:** the verifier `rverify.py` changed during the session and not every certificate was re-run with its final version; the emptiness of 88 regions was cross-checked by LP only for about 22 of them; one orientation per region; several breaches of the one-process limit (no effect on results).
- **Observation worth keeping:** where the S5 tree is feasible and growth then succeeds, D is near-sc (almost all mass on one sc mask, small defect cells). #4 is different: its feasible D has n = (1/3,1/3,1/3) and D(1,2) = D(2,1) = 1/3.

---

## Lane report (verbatim hand-back)

# L-QR final report: the residual class (a) supports

**27 of the 30 residual supports are Certified dead for all N; #4, #10 and #19 stay Open.** In addition, 20 of the 21 supports that L-QH killed by nested lemmas are re-certified with the same method (all but #8). Nothing was committed by me and no other lane's file was modified.

The proof document for a blind referee is `/home/user/erdos811-workspace/prover/lanes/LQR/RPROOF.md` (md5 aa1c6474382ddd3379d29aaaffb479e0). It has one table row per region with hypotheses, symmetry, certificate file, md5 of the uncompressed certificate, cut counts, CNF header, file clause count, CNF md5 and both verdicts.

## 1. Statement proved for each certified support

**K(S):** for every N there is no covering RF family of balanced words with a pair (u,v) such that, after one colour permutation (and possibly exchanging u and v), supp D_uv = S exactly and (u,v) has minimum agreement among the non-sc pairs.

- **Certified (27):** 1, 2, 7, 9, 12, 13, 15, 16, 17, 18, 20, 23, 24, 25, 27, 32, 33, 35, 40, 46, 47, 48, 49, 50, 51, 52, 53.
- **Dropped as instructed:** 3 and 22 (L-QD).
- **Open:** 4, 10, 19.

## 2. Method

**Cover of D-space ("diag" scheme).**
- Take d, c2 with the two largest diagonal cells of D. The region hypotheses are D(d,d) ≥ D(g,g) and D(c2,c2) ≥ D(g,g) for the other diagonal colours g.
- Exhaustive by taking a maximum; ties are harmless.
- The only symmetry used is renaming by Stab(S): one certified instance per orbit of unordered colour pairs. The stabiliser elements are listed under each table in RPROOF.md.
- For the pure star this is exactly S5's hypothesis.
- #18, #51 and #53 use the variant "two smallest leaf sums" s_l = D(m,l) + D(l,m); it fails on #46, where diag works.

**Trees.**
- **Hand tree T(d,c2)** (S5's): p covers a (d,d)-row in colour c2; conditional q on (g,g,g)-rows. It suffices for 15 supports: 9, 13, 15, 18, 23, 24, 25, 32, 35, 40, 46, 48, 49, 51, 53.
- **Grown level 2.** Where T(d,c2) is feasible, conditional nodes "if a row of (u,v,p)-type σ exists, q covers one in colour c3 ∉ σ" are added for the types σ present in the feasible LP solution. One or two rounds (48–118 nodes) gave infeasible instances for 1, 2, 12, 16, 17, 20, 27, 33, 47, 50, 52, and for 7 with a split. The certified object is the final instance alone; node lists are in the certificates and in Appendix A.
- **No hypothesis at all:** #16, #17 and #33 each fall to one grown instance (p covers a (1,1)-row in colour 0). #18 falls to T(4,4;5) with an empty hypothesis list.
- **Split:** #7 region {2,5} is cut by D(0,4) ≤ D(4,4) / D(4,4) ≤ D(0,4), with the hand tree on one half and a grown tree on the other.
- **Empty regions:** 88 certificates are closed by one verified cut with an empty clause (the hypotheses contradict balance). `rempty.py` (an LP on D alone) confirmed emptiness on all of them that existed when it was run, about 22; it was not re-run on the later ones.

**Observation.** In the regions where the hand tree is feasible and growth then succeeded, D is near-sc: almost all mass on one sc mask, with small defect cells. The regions still open are of a different kind or hit the time cap.

## 3. Certification

`rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6) is my own code, with no import of `dq.py`, `dqverify.py` or `r28_verify.py`. For every certificate it:
- checks legality of the instance and rebuilds the CNF from the definitions;
- re-derives every stored cut and every image under every instance automorphism from the integer multipliers; the automorphisms are generated by the verifier, not read from the certificate;
- runs CaDiCaL (DRAT) and drat-trim, and records md5, header and file clause count.

**Totals.**

| | count |
|---|---|
| distinct certificates verified | 245 |
| UNSATISFIABLE + drat-trim VERIFIED, header = file | 157 |
| one verified cut with empty clause | 88 |
| cut verifications from multipliers | 493,896 |
| failures | 0 |

The largest certificates are `r7_diag_grow_52_out_44le04` (`p cnf 39602 395978`), `r12_diag_grow_32_out` (`p cnf 47193 496031`) and `r52_diag_grow_51_out` (`p cnf 50626 479852`).

**Caveat on the verifier version.** `rverify.py` changed during the session: a closure bug was fixed before any record of record, then the empty-clause handling and the gzip reader were added. Records made before about 03:17 UTC come from those intermediate versions; the cut, CNF and automorphism code did not change after the first fix. I did not re-run all certificates with the final md5. The six largest, all 21 N2 supports and the #10 certificates were run with the final version.

**Cross-check.** L-QD's `dqverify.py` (md5 9aeef528eb8b1854402a98e4fd914064) was run on four certificates only: `r51_s5_34_both` (an early test, not of record), `r15_diag_23_hand`, `r18_sum_45_hand`, `r46_diag_34_hand`. Same variable counts, UNSAT, VERIFIED.

**Engine.** L-QD's `dq.py` was unchanged from my first copy (md5 ff5e5f1f…, kept as `dq_lqd_ff5e5f1f.py`) when I re-checked after your message. My copy has one patched line (a crash on a cut with no node); its md5 is 7277530c5457d4c9295cacc43081402a. Only integers are read from the engine.

**File sizes.** Every certificate above 150 kB is stored as `.json.gz`; the largest file is 14.5 MB and `certs/` is 111 MB. `rverify.py` reads both forms and records the md5 of the uncompressed content. The certificates above 20 MB at the time of compression (six) were re-verified from the `.gz` before the original was removed; smaller ones were checked byte-identical. The 126 MB `.json` for #10 is removed; your `.gz` has matching md5 da84e9ba…. Exports now go to scratch first and are stored compressed if large.

## 4. The 21 N2 supports of L-QH (QPROOF §9.2)

- **Re-certified, same standard (20):** 0, 5, 6, 11, 14, 21, 26, 28, 29, 30, 31, 34, 36, 37, 38, 39, 41, 42, 43, 44.
  - Hand trees alone: 0, 5, 6, 21, 28, 30, 31, 34, 36, 39, 41, 43.
  - With grown trees: 11, 14, 26, 29, 37, 38, 42, 44.
- **Not re-certified: #8.** Region {4,5} reached the 1,100 s cap in both orientations (undecided); its other regions are certified. For #8 the class (a) count still rests on L-QH's N2 certificate.
- The word-level validation of section 5 was not repeated for this group.

## 5. Validation (Evidence)

- **Word level, own encoder (`rwl.py`).** Models are decoded with `--modelalllits=1`, checked against the CNF and brute-forced. 443 instances on 58 certificates at N = 30–72 with hypothesis-satisfying D: all UNSAT. These sizes are small.
- **Boundary tests (`rnearq.py`), 7 supports, N = 66–120.** At the engine's feasible D* (hypotheses violated) the tree is SAT at word level and brute-force OK. At the nearest integer D inside the region it is UNSAT. A first test on #51 at N = 138 gave the same pattern. For 11 further certificates the tree is infeasible even without its hypotheses, so the hypotheses were not needed there; 2 were undecided.
- **Grown certificates (`rgrowval.py`), 7 certificates, N = 36–90.** At the feasible D of the base tree, the base tree is SAT (brute-force OK) and the grown tree is UNSAT.
- **Kill tests on the split family.**
  - Hand trees: 42 of 42 FEASIBLE (N = 12, 18).
  - Growth loop: 5 runs, never INFEASIBLE, but all UNKNOWN at the cap (150 s and 851 s). This test is weak.
  - Cut-level test (`rkillc.py`): the grown instance is realised by actual family words and every engine cut is evaluated on the true configuration. 8,485 cuts, 0 false. The negative control (p replaced by a random word) gives 45 false cuts, so the test can fail.

## 6. Open supports, with feasible data (details in RPROOF §6 and §6b)

- **#10** `111.../111.../11...1/...11./...11./..1..1`
  - Region {0,5},{1,5}: **Certified** by the split D(3,4) ≤ D(3,3) / D(3,3) ≤ D(3,4). Hand half: `p cnf 3538 32632`. Grown half: 76 nodes, 62,852 cuts, `p cnf 41485 431293`, certificate md5 da84e9ba…. Both VERIFIED.
  - Region {0,1}: Open. The hand tree is feasible with all six conditional nodes active; the growth run was interrupted and not repeated.
  - Region {3,5},{4,5}: Open. Four single splits were probed; the hand tree stays feasible in each.
- **#19** `.11..1/111.../1.1.../...11./...11./1....1`
  - Region {3,5},{4,5}: Open, with a lead. With D(0,1) ≤ D(1,1) the hand tree T(5,3) is not feasible within 25 s (1,158 cuts); the other half is feasible in under 1 s. This is the #7 / #10 pattern. Both runs were stopped when the lane went to one process.
  - Region {1,2}: growth undecided at 1,100 s (78 nodes).
- **#4** `...111/.11.../.11.../1..1../1...1./1....1`
  - Both regions are feasible for the hand tree with all six conditional nodes active, at a D that is not near-sc: n = (1/3, 1/3, 1/3), D(1,2) = D(2,1) = 1/3 for T(3,4). No growth run was made.
- No feasible answer of the engine on these three was realised as explicit words for the full family; "FEASIBLE" is about one tree in one region.

## 7. Trade-offs and process notes

- **Caps.** Hand trees 240–400 s per orientation; growth 1,100 s per invocation. #7 half B used a second resumed invocation: saved cuts are re-derived from their integers on reload. UNKNOWN means the cap was reached.
- **Orientations.** One orientation per certified region. The growth runs on #2, #10, #19 and the N2 group tried one orientation only (#8 tried both).
- **Splits.** Only single-inequality splits found by 20–40 s probes were used; there was no systematic search.
- **Abandoned.** The generic all-cells depth-1 design with free D was inconclusive at 150 s on about 14 supports and was dropped.
- **Process limit breaches (my chaining mistakes).** Short probes and validations overlapped heavy jobs several times. After the one-process limit, a #10 chain I believed stopped kept running from about 03:17 to 03:54 UTC, and a duplicate N2 queue ran from 04:13 to 04:19 UTC. Both produced valid results, and I stopped the duplicate when I found it. Each single process stayed under 20 minutes.
- **Logs.** The scratch logs are copied to `LQR/logs/`; the tools fall back to that directory if the scratchpad is cleared.

## Files (all in `/home/user/erdos811-workspace/prover/lanes/LQR/`)

- RPROOF.md
- rverify.py
- rlist.py
- rtree.py
- rsum.py
- rgrow.py
- rwl.py
- rkillc.py
- rfinal.py
- certs/
- logs/

Scratch: `/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/`.
