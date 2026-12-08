# The Lean 4 formalization

This is the Lake project `Erdos811`. It uses Lean `v4.37.0-rc1` (see `lean-toolchain`) and Mathlib at the
same tag, pinned in `lake-manifest.json`.

## What is proved

```lean
theorem Erdos811.erdos811_C6_proved :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ
```

The theorem is in [`Erdos811/Remaining/Final.lean`](Erdos811/Remaining/Final.lean). Its axioms are
`propext`, `Classical.choice`, `Quot.sound` and 1,835 `native_decide` checker runs, with no `sorryAx`.

The sources contain one `sorry`. It is the stub `erdos811_C6` in
[`Erdos811/Statement.lean`](Erdos811/Statement.lean), which fixes the target statement. `Final.lean` checks
that the proved theorem has exactly that type, and nothing depends on the stub.

## Where to start

| File | Contents |
|---|---|
| [`Erdos811/Statement.lean`](Erdos811/Statement.lean) | the definitions and the target statement, with sanity examples |
| [`Erdos811/Nonvacuous.lean`](Erdos811/Nonvacuous.lean) | balanced colourings exist exactly when $d$ is even |
| [`Erdos811/Remaining/Final.lean`](Erdos811/Remaining/Final.lean) | the final theorem and its axiom check |
| [`../docs/AUDIT.md`](../docs/AUDIT.md) | how to check that the statement says what the theorem says |
| [`REBUILD.md`](REBUILD.md) | the record of the full rebuild from a clean clone |

## Building

The statement and the non-vacuity theorem build in a few minutes:

```sh
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get                                    # prebuilt Mathlib; do not build Mathlib from source
lake build Erdos811.Statement Erdos811.Nonvacuous
```

The whole proof takes about 3 hours on 4 cores, and needs 15 GB of RAM and about 32 GB of disk. Most of
that time goes to regenerating the 3,883 proof files that are too large to store in git:

```sh
scripts/rebuild_from_clone.sh all      # resumable; `... status` shows progress
```

## Set-up from nothing

Install elan as above. The toolchain is downloaded on first use of `lake`. `lake exe cache get` downloads
the prebuilt Mathlib (about 470 MB, 7 GB unpacked). The rebuild script also needs git, gcc, make and
Python 3 with `numpy scipy python-sat`.

## Development notes

[`WORKLOG.md`](WORKLOG.md), `BLUEPRINT.md`, `CORE_PLAN.md`, `QDET_PLAN.md` and `ALIGNMENT.md` are the
working notes of the formalization, kept as a record. They include a file-by-file description of the
sources and the individual build stages. They describe intermediate states and are not needed to check
the proof.
