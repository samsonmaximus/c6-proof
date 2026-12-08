## 6. What is open, what was not done, and process notes

**Open among the four targets: none.** Every region of the diag cover of #19, #10, #4 and #8 has a certificate (or two split
halves) accepted by `rverify.py`; §4c re-derives the covers from the certificates. With `RPROOF.md` (27 residual supports and
20 of the N2 group, ref1 by REF_32) this would give K(S) for all 30 residual supports of class (a) and all 21 supports of the
N2 group, once round 2 is refereed. The round-2 part is **Certified by the lane, unrefereed**.

What the certificates of round 2 depend on, beyond round 1:

- the independence of tree and region (§1), which is one sentence about Theorem 3.2 of `DPROOF.md` and should be checked by a
  referee (§8, item 1);
- twelve certificates produced in round 1 for regions of the then open supports (3 for #19, 2 for #10, 1 for #4, 6 for #8, of
  which five are empty-clause certificates). They were on file but not in the tables of `RPROOF.md`, so REF_32 did not see them.
  They are verified by `rverify.py` in round 2 with the same standard as everything else.

Not done, and trade-offs:

- **No second certificate per region.** One instance per region was accepted as soon as it verified; `r19_reg12_T25.json`
  (region {1,2} of #19 by T(2,5), `p cnf 3248 30057`, verified) is an extra and is not part of the cover.
- **Caps.** The scans used 50 to 150 s per tree; the last region (#4, {1,2}) needed one run of T(1,3) with a cap of 1,000 s and
  finished in 959.7 s (4,270 cuts). A tree reported UNKNOWN in §5 is undecided, nothing more.
- **Things planned in the task list that turned out unnecessary and were not run:** growth in region {1,2} of #19, the S3 design
  and splits on D(1,2) for #4, growth for #8, off-diagonal first words, L-QD's RG / L2g designs, L-QT's triangle-rule engine.
  The only split added in round 2 is the one of #19, region {3,5} {4,5} (item 1 of the task list), which was finished before the
  scan device was tried; that region was not re-scanned for a split-free certificate.
- **Feasible answers** (the lead's question "near-sc or of another kind"). §5 gives, for every tree that stayed FEASIBLE in a
  formerly open region, D in units of λ, the number of active conditional nodes and the defect (mass of D outside the best sc
  mask; the total mass is 6 λ). The defect does not separate two kinds sharply: for the trees T(d,c2), T(c2,d) of round 1 it is
  0.12 to 0.33 λ where no conditional node is active (#19 {3,5}; #10 {0,5}, {3,5}) and 0.42 to 0.93 λ where the conditional
  nodes are active (#19 {1,2}; #10 {0,1}; #4 both regions; #8 {4,5}); round 1 called the second group "not near-sc" by eye
  (mass spread inside a 2 × 2 or 3 × 3 block instead of sitting on a permutation pattern). Other trees of the scans are
  FEASIBLE with all six nodes active at defect 0.14 to 0.18 λ, and with no node active at defect 1.00 λ. What is measured, not
  judged: for six of these trees, one in each formerly open region except #19 {3,5} {4,5}, §7d shows that the tree is realised by actual words at an integer version of its feasible D
  (N = 66 to 144, models brute-force checked), and that the certified tree of the same region has no words at the same D.
  So for those trees FEASIBLE was the true answer at that D and N, and no cap would have changed it: the first word was the
  wrong one for the region. Changing the first word, not growing the tree, closed the regions. (Small N; Evidence.)
- **Validation is Evidence only** (§7): word level at N between 30 and 144, and kill tests of the device on the split family.

Process notes (round 2):

- One engine or solver process at a time through a queue (`rq2.sh`, `queue2.txt`); assembling this file and the cover check
  ran as a second light Python process, as allowed.
- A bug in the resume loop of `runres2.sh` (it tested for the word UNKNOWN anywhere in the output, and the history of a finished
  INFEASIBLE run contains it) started a third, useless invocation of the #19 growth run after the certificate had already been
  exported; it was killed after about 25 minutes. The certificate of record is the one exported by the second invocation
  and it is the one verified. The loop test is fixed.
- `rgrow.py`: the reload of saved cuts on resume is now counted against the budget of the invocation.
- `RPROOF.md` was not edited (md5 aa1c6474382ddd3379d29aaaffb479e0); `rfinal.py` no longer writes to it.
