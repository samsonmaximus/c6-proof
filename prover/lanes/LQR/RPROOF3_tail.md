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
