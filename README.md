# Rainbow hexagons in balanced 6-colourings

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24987537.svg)](https://doi.org/10.5281/zenodo.24987537)

Colour the edges of a complete graph with six colours so that every vertex meets the same number of edges
of each colour. Must some 6-cycle have six different colours? Erdős and Tuza asked this in 1993 and
suspected the answer was no. This repository proves that the answer is yes for all large graphs, and
checks the proof in Lean 4.

> **Theorem.** There is $d_0$ such that for every $d \ge d_0$, every edge-colouring of the complete graph
> $K_{6d+1}$ with six colours in which every vertex meets exactly $d$ edges of each colour contains a
> 6-cycle whose six edges have six different colours.

This is the $C_6$ case of [Erdős Problem 811](https://www.erdosproblems.com/811). It is sharp: if each
vertex is only required to meet at least $d-1$ edges of each colour, there are colourings with no such cycle.

## Start here

| If you have | Read |
|---|---|
| 5 minutes | [`paper/summary.pdf`](paper/summary.pdf), a two-page summary of the proof |
| an afternoon | [`paper/rainbow-hexagons.pdf`](paper/rainbow-hexagons.pdf), the paper. Section 2 works one case by hand. |
| Lean, and doubts | [`docs/AUDIT.md`](docs/AUDIT.md), how to check that the formal statement says what the theorem says |

## The proof in four sentences

One colouring comes close to a counterexample: split the vertices into two halves, use three colours
inside the halves and the other three between them. A parity count shows it has no rainbow 6-cycle, but
it cannot be exactly balanced, because each half would need $3d+1$ vertices. The proof shows by hand that
a balanced colouring close to such a split contains a rainbow 6-cycle, and then that a balanced colouring
without one must be close to a split. The second step reduces to 14,101,731 cases, each closed by a
certificate that combines linear-programming duality with a SAT refutation.

## Status

| | |
|---|---|
| Formal proof | Complete. The theorem is `Erdos811.erdos811_C6_proved` in `lean/Erdos811/Remaining/Final.lean`. It depends on no `sorry`. Its axioms are Lean's three standard ones plus 1,835 `native_decide` checker runs. |
| Full rebuild | Succeeded from a clean clone on 1 Dec 2026, in 2 h 50 min on 4 cores, 8.3 CPU-hours ([`lean/REBUILD.md`](lean/REBUILD.md)). |
| Non-vacuity | Proved. A balanced colouring of $K_{6d+1}$ exists if and only if $d$ is even (`Erdos811.exists_balanced_iff` in [`lean/Erdos811/Nonvacuous.lean`](lean/Erdos811/Nonvacuous.lean), standard axioms only). |
| Range | All large $d$. The threshold $d_0$ is not explicit. The case $d=2$ ($K_{13}$) was settled separately by SAT, and the cases in between are open. |

## The statement in Lean

The definitions are in [`lean/Erdos811/Statement.lean`](lean/Erdos811/Statement.lean). They use Mathlib's own
notions of edge labelling and regular graph:

```lean
abbrev Colouring (V : Type*) := TopEdgeLabeling V (Fin 6)          -- 6-colouring of the edges of K_V

def Balanced (d : ℕ) (χ : Colouring V) : Prop :=                    -- every colour class is d-regular
  ∀ c : Fin 6, (χ.labelGraph c).IsRegularOfDegree d

def cycleColour (χ : Colouring V) (f : Fin 6 ↪ V) (i : Fin 6) : Fin 6 :=
  χ.get (f i) (f (i + 1)) (f.injective.ne (fin6_ne_succ i))        -- colour of edge f i — f (i+1), mod 6

def HasRainbowC6 (χ : Colouring V) : Prop :=                         -- 6 distinct vertices, 6 distinct colours
  ∃ f : Fin 6 ↪ V, Function.Injective (cycleColour χ f)

theorem erdos811_C6_proved :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ
```

[`docs/AUDIT.md`](docs/AUDIT.md) walks through how to check that this statement says what the theorem says
and is not vacuous.

## How to check it

There are three levels. Each takes more time and gives more assurance.

**Level 1: the experiments, two minutes.** You need a C compiler and Python 3.

```sh
cd paper/checks && sh run_all.sh      # compare out/*.log with the committed copies
```

This reruns the experiments of the paper (§12.4): the sharpness colouring, random and annealed balanced
colourings, the recount of the split-compatible supports, and the case worked by hand in Proposition 2.1.

**Level 2: one certificate from start to finish, 30 seconds.** An independent verifier rebuilds the
certificate of §7.3 from its integer multipliers. CaDiCaL then refutes the clause set and drat-trim checks
the refutation. The commands are in [`paper/checks/README.md`](paper/checks/README.md). You should see
`p cnf 8668 91977`, `s UNSATISFIABLE`, `s VERIFIED`.

**Level 3: the whole formal proof, about 3 hours on 4 cores.** You need 15 GB of RAM and about 32 GB of
disk, plus git, gcc, Python 3 with `numpy scipy python-sat`, and elan.

```sh
lean/scripts/rebuild_from_clone.sh all      # resumable; `... status` shows progress
```

The script builds CaDiCaL, drat-trim and kissat at pinned commits. It regenerates the 3,883 proof files
that are not stored in git from the certificates in `prover/lanes/` and `pc_jobs/`, builds the proof, and
checks that `#print axioms Erdos811.erdos811_C6_proved` shows only the standard axioms and `native_decide`.

A GitHub Action ([`.github/workflows/statement.yml`](.github/workflows/statement.yml)) builds the statement
and the non-vacuity theorem on every push.

## What you have to trust

You can take either of two routes. Neither depends on the other.

- **The formal route.** Trust Lean's kernel, and Lean's compiler for the `native_decide` runs. Every
  checker run that way has its soundness proved in Lean. Then check that the definitions above say what
  the theorem says, which takes about 60 lines of reading.
- **The paper route.** Read the hand proofs of Part I (Sections 3–6: the exact step, limits, sampling, and
  the reduction to the Pair Theorem and the Local-to-Global Theorem, called `Qdet` and `Pprime` in Lean)
  and of the certificate soundness theorems (Section 7 and Appendix C). Then trust the SAT tools CaDiCaL
  and drat-trim for the case analysis.

## Layout

| Path | Contents |
|---|---|
| `paper/` | the paper (`rainbow-hexagons`), the two-page summary (`summary`), the component-by-component verification record (`verification-record`), each as LaTeX and PDF |
| `paper/checks/` | the experiments of §12.4, with their outputs |
| `lean/` | the Lake project: `Erdos811/` sources, `data/` certificate data read by Lean, `scripts/` the rebuild |
| `lean/Erdos811/Statement.lean` | definitions, sanity examples (the cyclic colouring of $K_{13}$ is balanced and has a rainbow $C_6$) |
| `lean/Erdos811/Nonvacuous.lean` | balanced colourings exist for every even $d$ |
| `lean/Erdos811/Remaining/Final.lean` | the final theorem |
| `prover/lanes/`, `pc_jobs/` | certificate inputs, verifiers and their records (see [`prover/README.md`](prover/README.md)) |

The data directories keep the names of the working repository, because the rebuild script and the Lean
sources refer to them by path. Renaming them would invalidate the rebuild of record.

## Use of AI

I did this work together with the AI systems Claude Fable 5.2 and Claude Opus 5.5 (Anthropic). They did
much of the detailed work: proofs, programs, certificates, the Lean formalization, and drafts of the text.
I posed the problem, directed the project, decided what to pursue and what to check, inspected the
computations, and read and edited the paper. I take full responsibility for its content.

You do not have to trust the AI systems, or me. The proof stands on the Lean formalization, which anyone
can rebuild, or on the proofs in the paper together with the certificates, which anyone can re-verify.

## Citing

Samson Fraser, *Every balanced 6-colouring of a large complete graph contains a rainbow hexagon*, 2026.
Zenodo. [https://doi.org/10.5281/zenodo.24987537](https://doi.org/10.5281/zenodo.24987537)

Code is under the MIT licence, and the paper text is under CC BY 4.0 (see `LICENSE`).
