
### 6b. Partial results and leads on the open supports

- **#10, region {0,5} {1,5}: Certified** by a split (§2e) on D(3,4) vs D(3,3), although #10 as a whole stays open.
  - half D(3,4) ≤ D(3,3): hand tree T(5,0); certificate `r10_diag_grow_50_out_34le33.json.gz`, md5 (uncompressed)
    `f57228008ca4ac59f2233584f6856534`; 1,897 stored cuts, all verified; `p cnf 3538 32632` = file; CNF md5
    `bfe4803bea1040b741a6b31b41ca27f2`; UNSATISFIABLE; drat-trim VERIFIED.
  - half D(3,3) ≤ D(3,4): T(5,0) + 68 grown nodes (76 nodes, 77 words); certificate `r10_diag_grow_50_out_33le34.json.gz`,
    md5 (uncompressed) `da84e9bad0a06d626a2cdb739a6b7381`; 62,852 stored cuts, all verified; `p cnf 41485 431293` = file;
    CNF md5 `f147f2c32dc463786704222ae9ba4e59`; UNSATISFIABLE; drat-trim VERIFIED.
- **#10, regions {0,1} and {3,5} {4,5}: Open.** {0,1}: the hand tree is feasible with all six conditional nodes active; a growth
  run was interrupted (machine limits) and not repeated. {3,5}: four single-inequality splits were probed
  (D(2,1) ≤ D(1,1), D(1,0) ≤ D(0,0), D(0,2) ≤ D(0,0), D(3,4) ≤ D(3,3)); the hand tree stays feasible within 1 s in each.
- **#19, region {3,5} {4,5}: Open, with a lead (Evidence).** With the extra hypothesis D(0,1) ≤ D(1,1) the hand tree T(5,3) was not
  found feasible in 25 s (1,158 cuts), while with D(1,1) ≤ D(0,1) it is feasible in < 1 s. This is the pattern of #7 and #10
  (hand tree on one half, grown tree on the other); the two runs were started and then stopped when the lane was limited to
  one process. Region {1,2}: growth from T(2,1) reached the cap (1,100 s, 78 nodes) undecided.
- **#4: Open.** Both regions are feasible for the hand tree with all six conditional nodes active (D is not near-sc there:
  n = (1/3, 1/3, 1/3), D(1,2) = D(2,1) = 1/3 in units of λ for T(3,4)). No growth run was made.
- In all the growth successes the feasible D of the hand tree was "near-sc": almost all the mass of D on one sc mask, with small
  defect cells (for instance #7: cells (0,4), (4,1), (1,0), (2,3), (3,2), (5,5) carry 0.78–0.89 each and the defect cells
  (0,5), (5,0) carry 0.11). The supports still open are the ones where a feasible D of the hand tree is of a different kind
  (#4, #10 {0,1}, #19 {1,2}) or where the cap was reached.

## 7. What a referee should check

1. **Lemma 2.1–2.3** (renaming and cover). The cover is "take the two largest diagonal cells" (resp. the two smallest sums);
   the only symmetry used is the stabiliser of S acting on unordered pairs of colours. `rtree.stab` and `rsum.pair_orbits`
   are 15 lines; the orbit lists are printed in §4.
2. **The hypotheses in each certificate are the ones claimed.** The verifier prints them (`instance` field); the table of
   §4 is generated from the certificate files (`rreport.py`), not from the engine's logs.
3. **Grown instances.** The node list of a grown certificate is part of the statement. Every node is "cov(parent, σ, c)"
   with one new word; the verifier refuses a node that is unconditional without being entitled to it.
4. **Empty clauses.** Rows marked "one verified cut with EMPTY clause": the cut rule applied to that cut says that some
   type with g > 0 is present, and there is none. The cut involves the root alone ("root-only cut": the hypotheses
   contradict balance and D ≥ 1 on S) or the root and the unconditional node p. `rempty.py` confirms by a float LP on D
   alone that each of these regions is empty (Evidence; the exact statement is the cut).
5. **Trust base.** `rverify.py` (exact integers), drat-trim, and the refereed statements listed in §0. Not trusted: the
   engine, the growth loop, CaDiCaL, floating point.
6. **What is NOT claimed.** Nothing about pairs that are not of minimum agreement among the non-sc pairs. Nothing about the
   supports of §6. The word-level runs of §5 are Evidence at the sizes stated, not proofs.

## 8. Reproduction

```
cd prover/lanes/LQR
python3 rverify.py certs/<name>.json <outdir> --log=<file.jsonl>     # one certificate: cuts, images, CNF, CaDiCaL, drat-trim
python3 rsum.py <idx> orbits                                          # orbits of colour pairs (sum scheme; rsum.pair_orbits(S, m, 'diag') for diag)
python3 rsum.py <idx> <d> <c2> <sec> scheme=diag export               # engine on the hand tree T(d,c2)
python3 rgrowsum.py <idx> <d> <c2> <sec> scheme=diag                  # growth loop from T(d,c2)
python3 rgrow1.py 17 1,1,0 - <sec>                                    # #17: growth from "p covers a (1,1)-row in colour 0", no hypothesis
python3 rwl.py certs/<name>.json <k> <count> <timeout> hyp            # word level at N = 6k
python3 rfinal.py                                                     # rebuild this file from the logs
```

Files: `rlist.py` (the 32 supports), `rtree.py` (trees, stabiliser), `rsum.py` (schemes, hypotheses, orbits), `rgrow.py`
(growth loop, checkpoint/resume), `rsumq.py` / `rgrowq.py` (queues), `rverify.py` (verifier), `rvq.py` (verification
queue), `rwl.py` (word-level encoder and brute-force checker), `rval.py` / `rnearq.py` / `rgrowval.py` (validation),
`rkill.py` / `rkillg.py` (kill tests), `rempty.py`, `rreport.py` / `rfinal.py` (this document), `dq.py` (engine, L-QD's
with one line patched), `dq_lqd_ff5e5f1f.py` (L-QD's engine as copied), `dqverify.py` (L-QD's verifier, used only as a
cross-check on three certificates), `certs/` (certificates).

## 9. Trade-offs, caps, and things not done

- **Time caps.** Hand trees were capped at 240–400 s per orientation, growth runs at 1,100 s per invocation (one or two
  resumed invocations where stated). "UNKNOWN" in §6 means the cap was reached, not that the instance is feasible.
- **One orientation.** For a region certified in the orientation (d,c2) the other orientation was not run. For the
  growth runs on #2, #10, #19 only the orientation (larger colour first) was tried.
- **Splits.** Only single-inequality splits found by quick probes (20–40 s) were used (#7). No systematic search for
  splits was made on #4, #10, #19.
- **Verifier cross-check.** L-QD's `dqverify.py` (md5 9aeef528eb8b1854402a98e4fd914064 at the time of copy) was run on three certificates
  only (`r15_diag_23_hand`, `r18_sum_45_hand`, `r46_diag_34_hand`): same variable counts, UNSAT, DRAT VERIFIED.
- **Word level.** Sampled, not exhaustive, and at N ≤ 144. The kill tests use one real family (the split family).
- **The 21 N2 supports** (§4b): hand trees with cap 240 s, one growth run per remaining region; no word-level validation for this group.
- **Process.** The lane was limited to one heavy process from 03:20 UTC; before that two were allowed. By mistakes in my job chaining, two or three of my jobs overlapped for parts of the session (see the lane report).
- **Engine patch.** `dq.py` line 495: `max(...)` over the nodes of a cut is taken over `[...] or [0]` (a cut with no node
  crashed the bookkeeping of symmetric images). No effect on any certificate: only integers are read from the engine.
