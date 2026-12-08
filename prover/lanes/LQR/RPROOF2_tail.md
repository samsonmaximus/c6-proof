## 8. What a referee should check

1. **Tree and region are independent** (§1). This is the only new argument of round 2 and all new certificates of §4 rest on it.
   Check in `LQD/DPROOF.md` (Theorem 3.2 and its proof) that the existence of the words of an instance uses only: Π covering,
   Π rainbow-free, (u,v) of minimum agreement among the non-sc pairs, supp D_uv = S; and that the hypotheses enter only as valid
   inequalities on D_uv. Then an instance (H_diag(d,c2), T(a,b)) is as legal as (H_diag(d,c2), T(d,c2)).
2. **Covers.** §4c re-derives the cover for every pair of diagonal colours from the certificates alone (hypotheses read from the
   certificate, H_diag computed, stabiliser enumerated). A referee should redo this with own code, as REF_32 did in round 1:
   every D satisfies H_diag(x,y) for its two largest diagonal cells; (π, swap) in Stab(S) carries a counterexample to a
   counterexample (`RPROOF.md` Lemma 2.1; needs |Δ| ≥ 2, true for the four supports: |Δ| = 5).
3. **Splits** (#19 region {3,5} {4,5}; #10 region {0,5} {1,5}): the two certificates carry the hypotheses of the region plus
   h ≥ 0, respectively −h ≥ 0, with the same h (§4c prints h).
4. **Certificates.** Re-run with an independent verifier: instance legality, CNF from the definitions, every cut and every image
   from the integer multipliers, CaDiCaL + drat-trim, header = clause count. The largest new one is
   `r19_diag_grow_53_out_11le01.json.gz` (69,761 cuts, `p cnf 49197 500678`).
5. **Grown instances** (Appendix A): the certified object is the final instance. Each node must be a coverage node with one
   parent, and a node whose type is not the requirement type of its parent must be conditional with its own type as trigger;
   `rverify.py` asserts this (instance legality) before anything else.
6. Nothing in §5–§7 is part of a proof.

## 9. Reproduction

```
cd prover/lanes/LQR
python3 rverify.py certs/NAME.json[.gz] OUTDIR --log=OUTDIR/rv.jsonl      # one certificate: cuts from integers, CNF, CaDiCaL, drat-trim
python3 rscanreg.py IDX d c2 CAP ['extra hyps'] [export] [first] [trees=ab,cd,...]   # hand trees T(a,b) under H_diag(d,c2)
python3 rgrowsum.py IDX a b TL scheme=diag [reg=d,c2] [xh='01<=11'] [resume]          # growth from T(a,b) under H_diag(d,c2) (+ split half)
python3 rcover2.py 19 10 4 8                                                         # the cover from the certificates alone
python3 rval.py certs/NAME.json[.gz] 2 120 12,16                                     # word level at hypothesis-satisfying D
python3 rkill2.py 5 3 12 1                                                           # kill test of the device on the split family
python3 rfinal2.py                                                                   # this file
```

Engine: `dq.py` (L-QD's engine, md5 7277530c5457d4c9295cacc43081402a, one patched line as in round 1; the original is kept as
`dq_lqd_ff5e5f1f.py`). Verifier: `rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6). Solvers: CaDiCaL (`solvers/cadical`),
drat-trim (`solvers/drat-trim`). The run logs of round 2 are copied to `logs/` (`round2.jsonl`, `scanreg.jsonl`, `rv.jsonl`,
`grow.jsonl`, `growx.jsonl`, `rval.jsonl`, `rgrowval.jsonl`, `rgrowwl.jsonl`, `rkill2.jsonl`, `probe2.jsonl`, `queue2.log`).
L-QT's triangle-rule engine was not used; every certificate of this file is of the L-QD kind (measure-coupled cut rule of `DPROOF.md`).
