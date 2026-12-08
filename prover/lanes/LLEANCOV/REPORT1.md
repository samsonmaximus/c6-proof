# L-LEAN-COV report 1 (hand-back)

> Lead note (29 Nov 2026): saved verbatim; lead verification in the ledger.

## L-LEAN-COV hand-back

`ClassBSinglesExcluded (Gstar avgBase)` is now proved in Lean, with all 17 region covers closed: 5 of 5 sample classes and 12 of 12 finite classes. `lake build Erdos811` succeeds with the new imports. There is no `sorry` and no `axiom`, and nothing is committed. Every build went through `flock … nice -n 10 taskset -c 2,3 timeout`.

### Statements proved (verbatim)
In `Erdos811/Cert/CoverSingles/All.lean`:
```lean
theorem coverSample_excluded :
    ∀ m ∈ RowDichSingles.coverSampleMasks, ExcludedFor (Gstar avgBase) (suppTables (maskSet m))
theorem coverFinite_excluded : ∀ m ∈ RowDichSingles.coverFiniteMasks, Excluded (suppTables (maskSet m))
theorem classBSinglesExcluded : ClassBSinglesExcluded (Gstar avgBase)
  -- = RowDichSingles.classBSinglesExcluded_of_rest coverSample_excluded coverFinite_excluded
```
The per-class theorems in the same file:
- `cov_s<cls> : ExcludedFor (Gstar avgBase) (suppTables (maskSet m))`. It is `ExcludedFor.of_thr_split Cert.Singles.excludedHi_c<cls>` applied to `covLo_s<cls>`, which says `ExcludedFor … (hReg (maskSet m) [thrLo])`.
- `cov_f<cls> : Excluded (suppTables (maskSet m))`.
- `reg_c<cls>_<k>`: one theorem per region.

The general tools are in `Erdos811/Cover/Sound.lean` and use only the standard axioms:
```lean
def hReg (S : Finset Cell) (H : List TableHyp) : Set Table := {D | tsupp D = S ∧ ∀ h ∈ H, HoldsT h D}
theorem Excluded.of_coverOk (hc : coverOk m Ctx regs = true)
    (h : ∀ H ∈ regs, Excluded (hReg (maskSet m) H)) : Excluded (hReg (maskSet m) Ctx)
theorem ExcludedFor.of_coverOk (h𝒢 : RenameStable 𝒢) (hc : coverOk m Ctx regs = true)
    (h : ∀ H ∈ regs, ExcludedFor 𝒢 (hReg (maskSet m) H)) : ExcludedFor 𝒢 (hReg (maskSet m) Ctx)
theorem Excluded.split (hn : negOk h₁ h₂ = true) (h1 : Excluded (hReg S (h₁ :: Ctx)))
    (h2 : Excluded (hReg S (h₂ :: Ctx))) : Excluded (hReg S Ctx)          -- and ExcludedFor.split
theorem excludedReg_of_checkDich (h : checkDich j1 l1 j2 l2 (cellsOfMask m) H Tc Z c r a F d = true)
    (hd : 3 ≤ d) (hd6 : d ≤ 6) : Excluded (hReg (maskSet m) H)
theorem excludedReg_of_checkCertH (h : checkCertH json lrat (cellsOfMask m) H d = true) (hd6 : d ≤ 6) :
    Excluded (hReg (maskSet m) H)
theorem excludedForReg_of_checkAvgAll (h : checkAvgAll jsons lrats (cellsOfMask m) H σ g kn kd c R C d = true)
    (hd6 : d ≤ 6) (hG : (⟨2, g2 g, (kn : ℚ) / kd⟩ : AvgTriple) ∈ 𝒢) : ExcludedFor 𝒢 (hReg (maskSet m) H)
theorem thrRegion_subset (S) (T) : thrRegion S T ⊆ hReg S (T.map thrHyp)
```
The same file also has the lemmas these rest on: `cover_table`, `transport`, `exists_order`, `holdsT_img` and `holdsT_or_of_negOk`.

### How a cover is proved (the order method, no LP)
`coverOk m Ctx regs` is in `Erdos811/Cover/Check.lean`, which does not import Mathlib. It checks every one of the 720 orders `L` of the colours. For each order it needs some element `(ρ, e)` of `stabList m` and some region such that every hypothesis `h` of the region either:
- has the form `diagHyp (i,j)`, with `ρ i` before `ρ j` in `L`; or
- has an image under `(ρ, e)` that equals, coefficient by coefficient, a hypothesis of the context `Ctx` (with a constant at most that one's).

`stabList m` is all of Γ (720 × 2 elements), filtered by "maps the mask to itself".

The soundness argument:
1. Sort the colours by `D(a,a)` (`List.mergeSort`).
2. Take the element `(ρ, e)` found for that order and set `σ = Equiv.ofBijective (ρ.getD ·)`.
3. The table of `actPair (σ⁻¹, e) u v` is `D ∘ actC ρ e`, with the same support. `Admissible.act` and `averaging_perm` then transport the triple.

This one argument covers the "+order" pairs and the hypotheses inside a pair. It does not need the maximal-image argument or `hypsOk`.

Per class:
- **8494:** the LP in L-SND's run is replaced by three exact splits on row 1 of the support. The splits are 2D(1,1)≥3D(1,3) or its opposite, 3D(1,1)≥2D(1,3) or its opposite, and 4D(1,1)≥D(1,3) or its opposite. Each opposite pair is checked by `negOk`, proved by kernel `decide`. The pieces are then:
  - the 8-orbit cover under context [2D(1,1)≥3D(1,3)]; the region(2,4) pair with `m_le` 2/5 carries that hypothesis;
  - the three m-interval pairs, each covered under its own context, using the transposition (4 5).
- **Sample classes:** the context is `thrLo = thrHyp (-50,-102)`. The "tlos" pairs and the averaging groups read their threshold from the context; the "all t" pairs need no threshold.
- **Averaging groups:** these are the region {2,5} of 47639 and 47640 and the region {1,5} of 49934. They use `gc47639`, `gc47640`, `gc49934` from `avgBase`, with κ = 32/6, 34/6, 30/6, c = 6, R = (6ℓ,0,…).
- **Class 11:** closed by the hypothesis-free certificate `LQD/certs/classb_21_L2g.json` (one region with H = []), not the b100011 tree.
- **Classes 1, 2, 3, 12, 23:** the LQR `b1000xx_*` files are plain instances (`checkCertH`, including the conditional-word trees `_L1`, `_44c5g45`).

### Axioms and counts
Full output is in `prover/lanes/LLEANCOV/axioms.out`.
- Every Sound theorem above uses only `[propext, Classical.choice, Quot.sound]`.
- **New `native_decide`: 138**, all in the 17 check modules. That is 118 region certificates (88 pairs, 24 single instances, 6 averaging groups) plus 20 covers (16 classes with one cover each, plus 4 for 8494).
- Kernel `decide`: 3 (the `negOk` splits of 8494).
- `cov_f1`: 3 standard + 5 native_decide. `cov_f8494`: 3 + 15. `cov_s47639`: 3 + 10.
- `classBSinglesExcluded`: 3 standard + 839 `native_decide`. That is RD's 696, plus these 138, plus the 5 `check_hi` of the cover classes.

### Negative tests
`Erdos811/Cover/Test.lean` has 32 `#guard`s, all passing. They show:
- Dropping any one region is rejected: each of the 4 regions of class 1, and one region of 8493. Under this method every region of every cover is needed.
- A wrong orbit map is rejected. With all of Γ in place of Stab(S), the single region {0,1} of 8493 is wrongly accepted; with `stabList` it is rejected. A transposition outside Stab is not in `stabList`.
- The 5103 low-region cover without its `t ≤ 2.04λ` context is rejected.
- A stronger threshold, or a different coefficient, is not taken from the context.
- The 8494 m-region is rejected without its half, and with a wrong context.
- `negOk` rejects pairs that are not opposite (3 cases).
- `diagOf` rejects hypotheses that are not exactly order hypotheses (3 cases).
- The enumeration sizes match `cover_check.py`: 720 orders, 1440 elements of Γ, and |Stab| = 2, 4, 4 for classes 8493, 8494, 1.

### Files
**Lean (new):**

| file | lines |
|---|---|
| `Erdos811/Cover/Check.lean` | 107 |
| `Erdos811/Cover/Sound.lean` | 356 |
| `Erdos811/Cover/Test.lean` | 82 |
| `Erdos811/Cover/Axioms.lean` | 26 |
| `Erdos811/Cert/CoverSingles/C<cls>.lean` (17, generated) | 33–231 each |
| `Erdos811/Cert/CoverSingles/All.lean` (generated) | 696 |

**Scripts:**

| file | lines | does |
|---|---|---|
| `lean/scripts/cov_list.py` | 265 | md5 against `LAUD/named_closures.json`, `LQT/ns_reg_closed.json`, `sf_closed.json`; groups files into regions; Python mirror of `coverOk`; `--neg` |
| `lean/scripts/cov_make.py` | 298 | `--lrat` into `lean/.lake/cov/`, `--lean` |

**Edits to existing files:**
- `lean/Erdos811.lean`: 5 imports appended.
- `lean/QDET_PLAN.md`: the two ClassBSingles status rows, plus a short L-LEAN-COV section.
- `lakefile.toml` is unchanged.

**Records** in `prover/lanes/LLEANCOV/`:
- `covers.json`: per class, the files and md5s, the regions and their parameters, and the cover tree.
- `lrat.jsonl` and `lrat_md5.json`: 223 LRAT files.
- `axioms.out`, `builds.jsonl`, `builds_summary.txt`.

### Costs
- **LRAT:** 223 files, all verified, 310 s of CPU with 2 jobs. 46 MB in total; the largest is 12 MB (`classb_21_L2g`).
- **Check modules:** 2.5–16 s each, about 2 minutes in all, peak 1.15 GB.
- **`All` and `Axioms`:** 4–5 s each, peak 4.1 GB (the Mathlib import).
- **Disk:** about 160 MB in all: 47 MB LRAT, 103 MB oleans, 6.5 MB IR. I emptied the `C*.c` files as L-LEAN-RD did; `lake build --no-build` still reports everything up to date.

### Departures and trade-offs
- My cover check is a sufficient condition that does not use the line-sum equalities. So it does not reproduce L-SND's finding that some regions are redundant (class 1 act01/act03, class 8493 act12s); here every region is used.
- 8494 is closed by splits rather than by a Farkas or LP certificate. No LP certificate was needed for any class.
- Region hypotheses are matched exactly as written in the files (passed as `H`). The checker compares the files' `hyps` with `H`.
- The coverage depth is d = 6 for all files, including the averaging groups.
- The default target now needs `.lake/cov/*.lrat`. They are regenerated by `python3 scripts/cov_list.py && python3 scripts/cov_make.py --lrat`.

### Errors found
None. All md5s match the records. Every pair conforms: the hexagon test holds, and a, r, c are distinct. The order method passes for all 17 covers.

### Remaining
Nothing remains for `ClassBSinglesExcluded (Gstar avgBase)`. The only open hypotheses of `erdos811_C6_of_parts` are now `Pprime`, `ClassBCubesExcluded` and `ClassAExcluded (Gstar avgBase)`.

