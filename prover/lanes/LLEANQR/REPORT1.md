# L-LEAN-QR report 1 (hand-back)

> Lead note (29 Nov 2026): saved verbatim; lead verification in the ledger.

## L-LEAN-QR hand-back

All three targets are proved and built under the lock: `namedQR_excluded`, `classAExcluded` (with `hcomp` discharged by `QA.classA_complete`, which had landed and was up to date), and the hypothesis-free `erdos811_C6_proved` you asked for. There is no `sorry` and no new `axiom`. Nothing was committed or pushed by me. Note that `git status` shows the `lean/` files and some `prover/lanes/LLEANQR/` records as already tracked, so someone committed them while I was working.

### Statements (verbatim)
```lean
-- Erdos811/Cover/QSound.lean (standard axioms only)
theorem Excluded.of_qcoverOk {m : Nat} {Q : List Quant} {St : List SCert}
    {regs : List (List TableHyp × List HCert)} (hc : qcoverOk m Q St regs = true)
    (h : ∀ r ∈ regs, Excluded (hReg (maskSet m) r.1)) : Excluded (suppTables (maskSet m))
-- Erdos811/Cert/ClassAQR/All.lean
theorem namedQR_excluded : ∀ S ∈ namedQR, Excluded (suppTables S)
-- Erdos811/Cert/ClassAQR/Final.lean
theorem classAExcluded_of_complete' (hcomp : …statement of classA_complete…) : ClassAExcluded (Gstar avgBase)
theorem classAExcluded : ClassAExcluded (Gstar avgBase) := classAExcluded_of_complete' classA_complete
-- Erdos811/Remaining/Final.lean (namespace Erdos811, at the lead's request)
theorem erdos811_C6_proved :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  erdos811_C6_of_cubes_QR Cert.Cubes.classBCubesExcluded Cert.ClassAQR.namedQR_excluded
example : type_of% @erdos811_C6 := erdos811_C6_proved
```

### `#print axioms`
Full output is in `prover/lanes/LLEANQR/axioms.txt` and `axioms_erdos811_C6_proved.txt`.

| theorem | standard | `native_decide` |
|---|---|---|
| `Excluded.of_qcoverOk` | `[propext, Classical.choice, Quot.sound]` | 0 |
| `namedQR_excluded` | same three | 222 (170 `check_r*_*`, 51 `cover_r*`, 1 `namedQR_masks`) |
| `classAExcluded` | same three | 606 |
| `erdos811_C6_proved` | same three | 1,835 |

- **New `native_decide` from this lane:** 222, all closed computations over concrete data.
- **What the 606 contains:** my 222, plus L-LEAN-STD's 45. The remaining 339 should be lean_qa's 335 certificates plus its data checks; I did not itemise them.

### Method
**Departure:** a new cover check, not `coverOk`. Lane L-SND's order method rewrites hypotheses modulo the line sums, and some supports need orders of sums of cells, which `coverOk` cannot express. The new check is `qcoverOk` in `Cover/QCheck.lean` (no Mathlib):
- **Quantities `Q`:** linear forms on the cells, closed under Stab(S). They are diagonal cells, single cells such as D(0,4), or sums such as D(0,l)+D(l,0).
- **Per-hypothesis certificate `(a,b,c,d,μ,ν)`:** on the cells of S, `d·h − c·(Q[a]−Q[b]) − μ[row] − ν[col] ≥ 0`, and `dκ ≤ Σμ+Σν`. So `h` holds whenever `Q[a] ≥ Q[b]`, or always if `c = 0` (e.g. a pinned colour).
- **Strict relations `Q[a] > Q[b]` on 𝒟(S):** orders that contradict them are skipped.
- **The check:** every permutation of `Q` (at most 7 quantities, at most 5,040 orders) needs some element of Stab and some region whose hypotheses all hold.

The soundness proof transports the table along γ, as `transport` does, and uses the line sums of balanced words.

### Counts
- **Covers:** all 51 pass. 170 of the 280 files are used (minimal covers). Every region of each minimal cover is needed: checked by `qr_list.py --neg` and by 51 `#guard`s in Lean.
- **Quantities per support:** 0 for 7 supports (a region that holds everywhere, e.g. r0 by `diag_45` alone); 4 for 14; 5 for 27; 6 for 1; 7 for 2.
- **Strict relations:** 27 in all. They are needed for residues 7, 12, 32 and 39.
- **Residue 51:** L-SND needed its LP search here. It is closed by its three "sum" regions with 5 quantities.

### Departures
1. **Files:** 170 of the 280 are used, not all of them.
2. **Pruned certificates:**
   - **What is cut:** the files' cuts that the LRAT refutation does not use are dropped (44,547 of 484,853 kept). S, minagr, hyps, nodes and auts are unchanged; Lean re-checks everything, hyps against `H` included.
   - **Why:** the used files are about 1 GB of JSON uncompressed (up to 133 MB each); pruned they are 89 MB.
3. **Proof sizes:** 12 large proofs were re-solved with kissat `--no-binary`, which made them 2–3× smaller.
4. **`.c` files:** the IR `.c` files of the `R*` modules were emptied after building, as L-LEAN-RD and L-LEAN-COV did.
5. **Proofs deleted:** the proofs and pruned files in `.lake/qr` were deleted after the build. Their md5s are in `qr_files_md5.json`. `lake build --no-build` still reports every target up to date.
6. **`Axioms` build outputs deleted:** Lake wrote a 544 MB warning log into `Axioms.trace`, so I deleted that leaf module's build outputs; the `#print` output is saved. `Remaining/Final.trace` is 248 MB for the same reason; I kept it, since that module is the deliverable.
7. **No lakefile changes.** Only `Cover.QCheck` and `Cover.QSound` are appended to `Erdos811.lean`, and `lake build Erdos811` succeeds.
8. **`QDET_PLAN.md`:** I changed the `ClassAExcluded` status row and appended a section.

### Negative tests (all pass)
- **`Drops.lean`, 51 `#guard`s:** every cover with any one region dropped is rejected.
- **`Test.lean`, 27 `#guard`s:**
  - enumeration sizes;
  - a wrong line multiplier, a wrong constant, a multiplier list of the wrong length, the opposite hypothesis, or a missing certificate is rejected;
  - residue 7 without its strict relations, or with them reversed, is rejected, and each half of its split is needed;
  - residue 51 with `c := 0`, a changed quantity, or a missing quantity is rejected;
  - `checkCertH` rejects a changed proof byte, a truncated proof, a dropped hypothesis, and another support.
- **Sanity check:** a false `#guard` fails to elaborate.

### Costs
- **LRAT generation:** 4,366 s with CaDiCaL plus 1,488 s with kissat, 2 jobs on cores 2,3. Final proofs are 1.31 GB of LRAT text (663 MB compact).
- **Lean check modules:** 51 of them, 1,121 s wall in all; the largest are R4 at 229 s and R24 at 190 s. Peak memory 1.7 GB.
- **Disk:** about 0.75 GB of `.olean`s in `Cert/ClassAQR`; `.lake/qr` is now 44 KB.
- **Tracked records:** under 1 MB.

### Files (lines)
- **Lean, hand-written:**
  - `Erdos811/Cover/QCheck.lean` 106
  - `Erdos811/Cover/QSound.lean` 344
  - `Erdos811/Cert/ClassAQR/Final.lean` 28
  - `Erdos811/Cert/ClassAQR/Test.lean` 75
  - `Erdos811/Cert/ClassAQR/Axioms.lean` 11
  - `Erdos811/Remaining/Final.lean` 24
- **Lean, generated:**
  - `Erdos811/Cert/ClassAQR/R<res>.lean` (51 modules, 41+ lines each)
  - `Erdos811/Cert/ClassAQR/All.lean` 1,072
  - `Erdos811/Cert/ClassAQR/Drops.lean` 216
- **Scripts:**
  - `lean/scripts/qr_list.py` 465: md5s, regions, LP certificates, Python mirror of the check, `--neg`
  - `lean/scripts/qr_make.py` 398: `--lrat`, `--kissat`, `--lean`
  - `lean/scripts/qr_build.py` 37
- **Records** in `prover/lanes/LLEANQR/`: `covers.json`, `lrat.jsonl`, `builds.jsonl`, `axioms.txt`, `axioms_erdos811_C6_proved.txt`, `qr_files_md5.json`, `validation.txt`.

### Errors found
None. Every file used was refuted, and every pruned file passed `engine check` before Lean. 240 of the 280 md5s match REF_32's records (the md5 of the decompressed text); the other 40 are not listed there.

### Remaining
Nothing remains for `namedQR_excluded`, `classAExcluded` or `erdos811_C6_proved`. These modules are outside the default target. Rebuilding them needs the proofs regenerated, about 1.6 h:
`python3 scripts/qr_make.py --lrat`, then `--kissat` on the 12 files listed in `lrat.jsonl`, then `--lean`, then `python3 scripts/qr_build.py`.
