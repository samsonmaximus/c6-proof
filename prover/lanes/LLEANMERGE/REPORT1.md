# L-LEAN-MERGE report 1 (hand-back)

> Lead note (29 Nov 2026): saved verbatim. Item 4 (P′ .lrat files never tracked) is a lead error, corrected in the ledger.

## L-LEAN-MERGE report: `lean_p/` and `lean_qa/` are merged into `lean/`, and `erdos811_C6_of_remaining` is proved

The consolidated theorem builds, and so does the default target `Erdos811`. There is no `sorry` and no `axiom` in any merged file; a grep finds the word only in one comment. No existing module was rebuilt. I committed nothing. `lean_p/` and `lean_qa/` are untouched.

### Statements (verbatim)
`lean/Erdos811/Remaining/Main.lean`, in the default target:
```lean
theorem erdos811_C6_of_remaining (hcub : Census.ClassBCubesExcluded)
    (hA : Census.ClassAExcluded (Gstar Census.avgBase)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  Census.erdos811_C6_of_parts pprime hcub Cert.CoverSingles.classBSinglesExcluded hA

example (hcub : Census.ClassBCubesExcluded) (hA : Census.ClassAExcluded (Gstar Census.avgBase)) :
    type_of% @erdos811_C6 := erdos811_C6_of_remaining hcub hA
```
(The file is in `namespace Erdos811`.)

I also added `lean/Erdos811/Remaining/ClassA.lean`, which you did not ask for. It is outside the default target because it imports L-LEAN-STD's `Cert/ClassA/Final`:
```lean
theorem erdos811_C6_of_cubes_QR (hcub : Census.ClassBCubesExcluded)
    (hQR : ∀ S ∈ QA.namedQR, Census.Excluded (Census.suppTables S)) : ... :=
  erdos811_C6_of_remaining hcub (Cert.ClassA.classAExcluded_of_QR hQR QA.classA_complete)
```
It has the same `type_of% @erdos811_C6` example. Lean accepts `QA.classA_complete` as L-LEAN-STD's hypothesis `hcomp`, so their constants and the merged ones match.

**Remaining hypotheses:**
- `ClassBCubesExcluded` (cube driver still running).
- `ClassAExcluded (Gstar avgBase)`, which by the theorem above reduces to `∀ S ∈ QA.namedQR, Excluded (suppTables S)` (the 51 L-QR supports).

### Axioms
All have `propext`, `Classical.choice`, `Quot.sound` plus the `native_decide` axioms below. Full lists are in `prover/lanes/LLEANMERGE/axioms_*.txt`.

| Theorem | `native_decide` axioms | Breakdown |
|---|---|---|
| `Erdos811.pprime` | 172 | 171 `rec_*` + `enumCheck_ok` (as in `lean_p`) |
| `Erdos811.QA.classA_complete` | 339 | 335 certificates + `gen_eq`, `tablesOk_eq`, `dataOk_eq` + lean's own `Census.maskImageOk_eq` |
| `Erdos811.erdos811_C6_of_remaining` | 1,013 | 172 P′, 357 `Cert.Singles`, 342 `Cert.RowDichSingles`, 138 `Cert.CoverSingles`, 2 `Census`, 2 `Cert` (`t3_check`, `star12_check`) |
| `erdos811_C6_of_cubes_QR` | 1,396 | the 1,013 above, + 335 QA certificates + 3 QA data checks + 45 `Cert.ClassA` |

### Files added to `lean/` (copied; originals left in place)
- **From `lean_p`:** `Erdos811/Pprime/` (all files, including `Cert/R000–R170` and `reps_tags.txt`), `PpMain.lean`, `data/pp/` (343 files, 24 MB), and `scripts/` as `scripts/pp/`.
  - Script paths were adjusted to `lean/`. `summarize.py` previously read `.lake/pp`; it now reads `data/pp`.
  - The `include_str` paths needed no change.
- **From `lean_qa`:** `Erdos811/QA/{IncludeBytes,Bridge,Counts,Sound,Assembly,Complete,Certs,Axioms,Tests}.lean`, `QA/Cert/` (335 files), `QADump.lean`, and `scripts/` as `scripts/qa/` with paths adjusted.
  - Data: `data/lrat/` → `lean/data/qa/lrat/`, `data/test/` → `lean/data/qa/test/`, plus `data/qa/MD5SUMS`; 36 MB in all.
  - Data md5s were checked.
- **Path edits in the QA files:** I changed the `include_latin1` paths in the 335 cert files, `Tests.lean` and `mk_certs.py`. Re-running `mk_certs.py` in a scratch copy reproduces `Cert/*`, `Certs.lean` and `MD5SUMS` byte for byte.
- **New files:**
  - `Erdos811/Remaining/{Main,Axioms,ClassA}.lean`.
  - `Erdos811.lean` gets 17 import lines appended: the Pprime modules, `QA.Complete`, `QA.Axioms`, `QA.Tests`, `Remaining.Main`, `Remaining.Axioms`.
- **Not copied, because identical to `lean/`'s:**
  - From `lean_p`: `Words`, `Masks`, `Lrat`, `ThmA/Inputs`. I diffed them; they differ only by the md5 header line.
  - From `lean_qa`: `Census/*`, `Lrat`, `Masks`, `data/census` (`lean_qa/scripts/check_copies.sh`: "copies OK").
  - Also from `lean_qa`: `QA/{Inflate,Core,Tree,FData,Pieces,RecData,Defs}` and `records.txt`. L-LEAN-STD had already copied these into `lean/`; `std_check_qa_copies.sh`: "QA copies OK".
- **Dropped:** `QA/ClassA.lean` (its `Defs.lean` already imports `Census.Excluded`) and `scripts/qa/check_copies.sh`.

### Lakefile diff (appended only; full diff in `prover/lanes/LLEANMERGE/lakefile.diff`)
```toml
[[lean_lib]]
name = "Erdos811Pp"
roots = ["Erdos811.Pprime.Clauses", "Erdos811.Pprime.Reps", "Erdos811.Pprime.Enum"]
precompileModules = true
[[lean_exe]]
name = "ppcube"
root = "PpMain"
[[lean_lib]]
name = "Erdos811QaCert"
roots = ["Erdos811.QA.Bridge", "Erdos811.QA.Counts", "Erdos811.QA.Tests"]
globs = ["Erdos811.QA.Cert.+", "Erdos811.QA.Bridge", "Erdos811.QA.Counts", "Erdos811.QA.Tests"]
dynlibs = ["+Erdos811.QA.Inflate:dynlib", "+Erdos811.QA.Core:dynlib", "+Erdos811.QA.Tree:dynlib", "+Erdos811.QA.FData:dynlib", "+Erdos811.QA.Pieces:dynlib"]
[[lean_exe]]
name = "qadump"
root = "QADump"
```
(The real file also has explanatory comments.)

I made the edit under the lock. Right after it, `lake build --no-build` reported all existing targets up to date: `Axioms`, `Cover`/`RowDich` axioms, `Census.Assembly`, Cubes `B000`/`B080`/`B086`/`All`, `Std.*`, `Cert.ClassA.*`, `QA.Defs`/`Pieces`, `CoverSingles.All`. The same check passed again at the end. The cube driver kept building batches 125–136 normally.

### Where this differs from the plans
1. **P′ checker library.** PPRIME_PLAN §8 says to add `Clauses`, `Reps`, `Enum` to `Erdos811Engine`. Per your rule I put them in the new library `Erdos811Pp` instead.
2. **QA computational modules are not in a precompiled library (QA_PLAN §7).** `Inflate`, `Core`, `Tree`, `FData`, `Pieces` were already library-`Erdos811` modules imported by L-LEAN-STD's built `Std.ClassA` and `StarsQD`.
   - Moving them into a precompiled library changes the traces of everything that imports them. I confirmed this in the Lake source and in a scratch project, where it rebuilt the dependents. So I did not do it.
   - Instead, the library `Erdos811QaCert` loads those modules' own shared libraries through `dynlibs`. Every module must be listed explicitly: listing only `Pieces` gave no speed-up.
   - This does run natively: `F0` takes 5.2 s here, against 23 s interpreted when measured in `lean_qa`.
3. **QA data paths** are now under `data/qa/`, and the scripts live in `scripts/pp/` and `scripts/qa/` (some script names collided with existing ones in `lean/scripts/`).
4. **The P′ `.lrat` files were never in git.** The commit message of `5aabf91` says the certificates are tracked in `lean_p/data/pp`, but only the 171 `.desc` files are; the global `*.lrat` rule in `.gitignore` excludes the `.lrat` files. I added `!lean/data/pp/*.lrat` to `.gitignore` (each ≤ 1.8 MB, 23.4 MB total); revert it if you prefer.
5. **Your check-in commits picked up my new files.** `31ab6e8` and `42e59ec` were made while I worked and include my files (`lakefile.toml`, `.gitignore`, `Remaining/*`, data). I did not commit them. Still uncommitted: `lean/Erdos811.lean`, `README.md`, `QDET_PLAN.md`.
6. **The root module was already out of date** before my edits (L-LEAN-STD had appended imports). The `lake build Erdos811` run above rebuilt it.

### Builds (cores 2,3, nice 10, under the lock; times in `prover/lanes/LLEANMERGE/build.jsonl`)
| Build | Wall time | Peak memory | Notes |
|---|---|---|---|
| `Erdos811.Pprime.Axioms` | 131 s | 4.5 GB | `enumCheck_ok` 75 s; 171 cert modules 0.3–1.0 s each, 105 s in all |
| QA certificates (6 chunks, so the cube driver could interleave) | about 381 s | 1.9 GB | |
| QA Mathlib modules and tests (`Bridge`, `Counts`, `Sound`, `Assembly`, `Complete`, `Axioms`, `Tests`) | about 50 s | 4.5 GB | |
| `Remaining.*` | 27 s | | |
| root `Erdos811` | 16 s | | |

All exited 0. Disk: about 480 MB of new build products plus 60 MB of data.

### README and QDET_PLAN
- **`lean/README.md`:**
  - A merge paragraph and file-table rows.
  - The build requirements now list `.lake/rd` (`rd_make.py --lrat`) and `.lake/cov` (`cov_make.py --lrat`), with the cube and std proofs as outside the default target.
  - A list of what is stored in `data/` (census, pp, qa, std) and how to regenerate it, plus the build costs.
- **`lean/QDET_PLAN.md`:** the status rows for `ClassAExcluded` and `Pprime` are updated, and an "L-LEAN-MERGE" section is added.

Everything is in `/home/user/erdos811-workspace/lean/` and `/home/user/erdos811-workspace/prover/lanes/LLEANMERGE/`.

