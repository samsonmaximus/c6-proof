# Alignment of `Erdos811.erdos811_C6` with the public statements of Erdős Problem 811

Lane L-FC, written 2026-11-28 23:51 UTC. All times below are UTC on 2026-11-28, read with `date -u`
next to the fetch command. Nothing was posted anywhere. Text marked "[from memory, not read]" was not
read from a source; there is none in this file unless so marked.

## 0. Summary

1. **Formal Conjectures has no merged statement of Problem 811.** On `main`
   (`7efc6d1`, committed 2026-11-28T23:01:37Z) the file `FormalConjectures/ErdosProblems/811.lean`
   does not exist (HTTP 404). erdosproblems.com/811 itself shows "Formalised statement? No".
2. **There is an open, unreviewed pull request, #8423** (opened 2026-11-27), that adds `811.lean`.
   It defines `IsBalanced` and `HasRainbowProperty` and states the main question and five clique
   variants. **It has no `C₆` statement.** The `C₆` case in its vocabulary is
   `HasRainbowProperty (cycleGraph 6)`.
3. **The names `erdos_811.parts.cycle_six` / `erdos_811.parts.clique_four` come from an unofficial
   draft** in `KitaKen1/erdos-811-lean` (`FClikelean/Erdos811.lean`), not from Formal Conjectures.
   Its `cycle_six` is tagged `@[category research open]` and asks for **every** order `6k+1`, `k ≥ 1`.
4. **Our target is equivalent to the PR-#8423 shape** `HasRainbowProperty (cycleGraph 6)`; every
   difference is a routine equivalence. **Our target is strictly weaker than the draft's
   `cycle_six`**: that needs, in addition, every even `d` with `2 ≤ d < d₀`. This is the one real
   difference.
5. Both bridges were type-checked once in a lane scratch file against our pin
   (`prover/lanes/LFC/BridgeScratch.lean`, axioms `propext, Classical.choice, Quot.sound`). They are
   not part of the `Erdos811` library.

## 1. Public statements, verbatim

### 1.1 erdosproblems.com (informal source)

Source: <https://www.erdosproblems.com/811> and <https://www.erdosproblems.com/forum/thread/811>,
fetched 23:42:57; LaTeX source <https://www.erdosproblems.com/latex/811>, fetched 23:46:01. The page
says "This page was last edited 14 October 2025" and "Formalised statement? No".

```text
Suppose $n\equiv 1\pmod{m}$. We say that an edge-colouring of $K_n$ using $m$ colours is balanced if
every vertex sees exactly $\lfloor n/m\rfloor$ many edges of each colours. For which graphs $G$ is it
true that, if $m=e(G)$, for all large $n\equiv 1\pmod{m}$, every balanced edge-colouring of $K_n$ with
$m$ colours contains a rainbow copy of $G$? (That is, a subgraph isomorphic to $G$ where each edge
receives a different colour.)
```

The remark that singles out `C₆` (verbatim, including the site's own garbled wording):

```text
In \cite{Er91} Erd\H{o}s credits this problem to himself, Pyber, and Tuza. This problem was explored in
a paper of Erd\H{o}s and Tuza \cite{ErTu93}. In \cite{Er96} Erd\H{o}s seems to suggest that this might
be true for every graph $G$, and specifically asks specific challenge posed in \cite{Er91} and
\cite{Er96} is whether, in any balanced edge-colouring of $K_{6n+1}$ by $6$ colours there must exist a
rainbow $C_6$ and $K_4$.
```

Note the two quantifiers on one page: the main question says "for all large `n`", the `C₆`/`K₄`
challenge says "in any balanced edge-colouring of `K_{6n+1}`", with no "large".

The forum thread has two comments. The one of 15 Sep 2026 (04:33) announces the KitaKen1 repository
and a "Lean-verified proof of the Axenovich–Clemen all-cliques conjecture", checked "with Lean 4.27.0".

### 1.2 Formal Conjectures, `main`

- <https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/811.lean>
  fetched 23:40:28: **HTTP 404, body `404: Not Found`**.
- Shallow clone of `main` at 23:43:29, commit `7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc`:
  `FormalConjectures/ErdosProblems/` contains `810.lean` and `812.lean`, no `811.lean`; no occurrence
  of `erdos_811` or `erdosproblems.com/811` in any `.lean` or `.md` file.
- Issue #956 "Erdős Problem 811": the GitHub HTML page and the GitHub API returned **HTTP 403**
  through this session's proxy ("GitHub access to this repository is not enabled for this session").
  Alternative used: a fetch-and-summarise tool, about 23:44. It reported (summary, **not verbatim**):
  open, opened 11 Oct 2025, labels `ams-05`, `erdos-problems`, `new conjecture`, no linked pull
  request, one comment (15 Sep 2026) announcing the KitaKen1 repository at commit `29f46d7`.

The only relevant definition on `main` is the rainbow predicate
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`, lines 146–150):

```lean
/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)
```

### 1.3 Formal Conjectures, pull request #8423 (open, unreviewed, **not merged**)

Source: <https://github.com/google-deepmind/formal-conjectures/pull/8423>, head commit
`8baab3182b9a809e81557987191d142bcc54b6e1` (2026-11-27T14:25:29+02:00), fetched with
`git fetch origin refs/pull/8423/head` at 23:44:13. The PR page (summary via the fetch tool, about
23:44): title "feat(ErdosProblems/811): add Erdős Problem 811", open, no reviews, no linked issue.
Full file: `prover/lanes/LFC/sources/FC_PR8423_811.lean.txt` (sha256 `2b87ae10…568b`).

```lean
open Filter SimpleGraph

namespace Erdos811

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. For $m \ge 2$ and $n \equiv 1 \pmod m$ this is
$\lfloor n/m \rfloor$, as on the problem page. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`. -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

/-- The set of graphs on `Fin k` with the rainbow property. -/
def erdos_811.answer (k : ℕ) : Set (SimpleGraph (Fin k)) := by sorry

@[category research open, question value, AMS 5]
theorem erdos_811 (k : ℕ) (H : SimpleGraph (Fin k)) :
    HasRainbowProperty H ↔ H ∈ erdos_811.answer k := by
  sorry

@[category research solved, AMS 5]
theorem erdos_811.variants.clemen_wagner (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (13 ^ k)) (Fin 6), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin 4)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  sorry

@[category research solved, AMS 5]
theorem erdos_811.variants.k4 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) := by
  sorry

@[category research solved, AMS 5]
theorem erdos_811.variants.axenovich_clemen (ℓ k : ℕ) (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin ⌊Real.sqrt ℓ + 7 / 2⌋₊)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  sorry

@[category research solved, AMS 5]
theorem erdos_811.variants.cliques (q : ℕ) (hq : 10 ≤ q) (hq4 : q % 4 = 2 ∨ q % 4 = 3) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  sorry

@[category research open, AMS 5]
theorem erdos_811.variants.cliques_conjecture (q : ℕ) (hq : 4 ≤ q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  sorry

end Erdos811
```

(Docstrings of the theorems omitted here; the definitions are complete.) There is **no `C₆`
declaration and no `parts.*` declaration** in this file. Note that it still tags
`cliques_conjecture` as `research open`.

### 1.4 `KitaKen1/erdos-811-lean` (unofficial draft plus a proof for cliques)

Source: <https://github.com/KitaKen1/erdos-811-lean>, `main` at
`08db49838fe629ed1d9b9d1190d5091c2bbbb407` (2026-09-15T12:49:51+09:00), cloned 23:40:43.
`FClikelean/README.md` says of the draft: "It is not an official Formal Conjectures file and has not
been reviewed, approved, submitted, or merged by that project." Full file:
`prover/lanes/LFC/sources/KitaKen1_FClikelean_Erdos811.lean.txt` (sha256 `f8be3814…cd4f`).

Definitions (`FClikelean/Erdos811.lean`, identical in `lean/Erdos811NaturalDefinitions.lean`):

```lean
open Classical Filter

namespace Erdos811

/-- A complete edge-colouring; diagonal values are dummy values, never edges. -/
structure CompleteEdgeColoring (V C : Type*) where
  color : V → V → C
  color_symm : ∀ v w, color v w = color w v

/-- Count the actual edges of colour c incident with v; exclude the diagonal. -/
def CompleteEdgeColoring.colorDegree {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] (κ : CompleteEdgeColoring V C) (v : V) (c : C) : ℕ :=
  ((Finset.univ.erase v).filter fun w => κ.color v w = c).card

/-- Every colour has degree (|V|-1)/|C| at every vertex. -/
def CompleteEdgeColoring.IsBalanced {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (κ : CompleteEdgeColoring V C) : Prop :=
  ∀ v c, κ.colorDegree v c = (Fintype.card V - 1) / Fintype.card C

/-- An ordinary, not necessarily induced, rainbow copy of G. -/
def HasRainbowCopy {α V C : Type*} (G : SimpleGraph α)
    (κ : CompleteEdgeColoring V C) : Prop :=
  ∃ f : α ↪ V, ∀ ⦃a b c d : α⦄,
    G.Adj a b → G.Adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      κ.color (f a) (f b) ≠ κ.color (f c) (f d)
```

The two six-colour challenges (all nine proof bodies in this file are `sorry`; the tags record source
status):

```lean
/-- Does every balanced six-colouring of `K_(6k+1)`, `k ≥ 1`, contain a rainbow C6? -/
@[category research open, AMS 5]
theorem erdos_811.parts.cycle_six :
    answer(sorry) ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ κ : CompleteEdgeColoring (Fin (6 * k + 1)) (Fin 6),
          κ.IsBalanced → HasRainbowCopy (SimpleGraph.cycleGraph 6) κ := by
  sorry

/-- Does every balanced six-colouring of `K_(6k+1)`, `k ≥ 1`, contain a rainbow K4? -/
@[category research solved, AMS 5]
theorem erdos_811.parts.clique_four :
    answer(False) ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ κ : CompleteEdgeColoring (Fin (6 * k + 1)) (Fin 6),
          κ.IsBalanced → HasRainbowCopy (SimpleGraph.completeGraph (Fin 4)) κ := by
  sorry
```

The main statement of that draft (for comparison with 1.3):

```lean
@[category research open, AMS 5]
theorem erdos_811.classification (α : Type*) [Fintype α] [DecidableEq α] :
    {G : SimpleGraph α | edgeCount G = 0 ∨
      (0 < edgeCount G ∧
      ∀ᶠ n : ℕ in atTop, Nat.ModEq (edgeCount G) n 1 →
        ∀ κ : CompleteEdgeColoring (Fin n) (Fin (edgeCount G)),
          κ.IsBalanced → HasRainbowCopy G κ)} = answer(sorry) := by
  sorry
```

The proved theorem (`lean/Erdos811NaturalTarget.lean`; "all cliques `q ≥ 4` fail"):

```lean
theorem erdos_811.variants.axenovich_clemen_all_cliques :
    ∀ q : ℕ, 4 ≤ q →
      ∀ n₀ : ℕ, ∃ n : ℕ,
        n₀ ≤ n ∧
        Nat.ModEq (q.choose 2) n 1 ∧
        ∃ κ : CompleteEdgeColoring (Fin n) (Fin (q.choose 2)),
          κ.IsBalanced ∧
          ¬ HasRainbowCopy (SimpleGraph.completeGraph (Fin q)) κ
```

README claims, **not re-checked here** (the proof was not compiled in this lane): the standalone file
`lean4web/Erdos811Lean4WebSingle.lean` (14,975 lines, sha256 `2a777ad2…cdcd`, which matches the file
cloned) "Passed from source; exit code 0; approximately 58 minutes" under Lean / Mathlib `4.27.0`
with `-M3072 -j1`, axioms `[propext, Classical.choice, Quot.sound]`. A text search of that file found
no `sorry`, `admit`, `axiom`, `#eval` or `unsafe`; `native_decide` occurs only in four comments.
The README states plainly that `C₆` is "OPEN; not solved here".

### 1.5 Ours

`lean/Erdos811/Statement.lean` (sha256 `9b82d3ea…9f25`), toolchain `leanprover/lean4:v4.37.0-rc1`:

```lean
abbrev Colouring (V : Type*) := TopEdgeLabeling V (Fin 6)

def Balanced (d : ℕ) (χ : Colouring V) : Prop :=
  ∀ c : Fin 6, (χ.labelGraph c).IsRegularOfDegree d

def cycleColour (χ : Colouring V) (f : Fin 6 ↪ V) (i : Fin 6) : Fin 6 :=
  χ.get (f i) (f (i + 1)) (f.injective.ne (fin6_ne_succ i))

def HasRainbowC6 (χ : Colouring V) : Prop :=
  ∃ f : Fin 6 ↪ V, Function.Injective (cycleColour χ f)

theorem erdos811_C6 :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ := by
  sorry
```

## 2. Mathematical comparison of the `C₆` statements

Write **T** for our target, **P** for `HasRainbowProperty (cycleGraph 6)` in the vocabulary of
PR #8423, and **K** for the right-hand side of the draft's `erdos_811.parts.cycle_six`.

| # | Aspect | Website | P (PR #8423 shape) | K (KitaKen1 draft) | T (ours) | Verdict |
|---|---|---|---|---|---|---|
| 1 | Which orders | main question: "all large `n ≡ 1 (mod m)`"; `C₆` challenge: "any … `K_{6n+1}`" | `∀ᶠ n in atTop, n ≡ 1 [MOD m] →` | `∀ k, 1 ≤ k →` on `Fin (6*k+1)` | `∃ d₀, ∀ d ≥ d₀` on `Fin (6*d+1)` | T ⇔ P routine. **T vs K: real difference** |
| 2 | Balanced | `⌊n/m⌋` edges of each colour at each vertex | `ncard (neighborSet) = (n-1)/m` | filter-card over `univ.erase v` `= (card V - 1)/card C` | colour classes `IsRegularOfDegree d` | routine |
| 3 | Colour type | `m = e(G)` colours | `Fin (cycleGraph 6).edgeSet.ncard` | `Fin 6` | `Fin 6` | routine, but needs a lemma (not `rfl`) |
| 4 | Colouring | edge-colouring of `K_n` | `TopEdgeLabeling (Fin n) (Fin m)` | structure `V → V → C`, symmetric, junk diagonal | `TopEdgeLabeling V (Fin 6)` | P: same type. K: routine conversion |
| 5 | Rainbow copy | "a subgraph isomorphic to `G` where each edge receives a different colour" | `∃ f : H.Copy ⊤, IsRainbow f.toHom C` | `∃ f : α ↪ V`, distinct edges of `G` get distinct colours | `∃ f : Fin 6 ↪ V`, `Injective (cycleColour χ f)` | routine |
| 6 | The cycle | `C_6` | `SimpleGraph.cycleGraph 6` | `SimpleGraph.cycleGraph 6` | hard-wired: edges `f i — f (i+1)`, `i : Fin 6` | routine (finite check) |
| 7 | Vertex type | `K_n` | `Fin n` | `Fin (6*k+1)` | `Fin (6*d+1)` (definitions for any `V`) | same |
| 8 | Wrapper | question | none for `C₆`; main theorem is `… ↔ H ∈ answer k` | `answer(sorry) ↔ …` | plain proposition | see 2.8 |

### 2.1 Orders: "all large" versus "all" (the real difference)

- **T ⇔ P, routine.** `Filter.eventually_atTop` turns `∀ᶠ n in atTop, Q n` into `∃ N, ∀ n ≥ N, Q n`.
  For `n ≥ 1`, `n ≡ 1 [MOD 6]` iff `n = 6*d + 1` with `d = (n-1)/6`. From `d₀` take `N = 6*d₀+1`;
  from `N` take `d₀ = N`. Since `n` is a bound variable, `obtain ⟨d, rfl⟩ : ∃ d, n = 6*d+1` removes
  every cast. `n = 1` (`d = 0`) is a genuine counterexample to the unbounded statement on `Fin 1`
  (trivially balanced, no 6-cycle), which is why K says `1 ≤ k` and why "large" is harmless.
- **T versus K, real.** K quantifies over every `k ≥ 1`. K ⇒ T (take `d₀ = 1`). T ⇒ K fails as a
  matter of logic: T says nothing for `d < d₀`. What is missing is exactly

  ```lean
  ∀ d, 2 ≤ d → d < d₀ → Even d → ∀ χ : Colouring (Fin (6*d+1)), Balanced d χ → HasRainbowC6 χ
  ```

  (odd `d` is vacuous by our `vacuous_of_odd`). `lean/BLUEPRINT.md` mentions constants of the order
  `d ≥ 1000`; the project's own note `extras/erdosbank-2026-10-10/811_rainbow_C6_K13_note.md` records
  a computer-assisted (SAT, not Lean) result for `d = 2` and says exhaustive search at `K₂₅` is out of
  reach. So a proof of T settles the website's main-question reading ("for all large `n`") for
  `G = C₆`, and does **not** settle the draft's `cycle_six`, nor the literal "in any … `K_{6n+1}`"
  reading of Erdős's challenge. The same note observes that a single small counterexample would not
  amplify for `C₆` (the lexicographic product creates a rainbow `C₆`), so the two readings are not
  known to be equivalent.
- Any public claim should therefore say "for all sufficiently large `n ≡ 1 (mod 6)`" and state `d₀`
  if it is explicit.

### 2.2 Balanced (routine)

With `n = 6*d+1` and `m = 6`: `⌊n/m⌋ = (n-1)/m = d`. The three formal versions count the same set
`{w ≠ v | colour(vw) = c}`:

- P uses `Set.ncard` of `neighborSet`, ours uses `degree`. Bridge:

  ```lean
  theorem isBalanced_iff (d : ℕ) (χ : Colouring (Fin (6*d+1))) : FC.IsBalanced χ ↔ Balanced d χ
  -- (6*d+1-1)/6 = d by omega; Set.ncard_eq_toFinset_card'; card_neighborFinset_eq_degree; rfl
  ```
- K uses a `Finset.filter` over `univ.erase v`; this is our own `balanced_iff_card` up to
  `w ≠ v` versus `v ≠ w` and the order of the two `∀`.

The website's `⌊n/m⌋` and the `(n-1)/m` of P and K differ only for `m = 1`; irrelevant for `m = 6`.
No version has a hidden extra hypothesis (none requires every colour to be used; for `d ≥ 1` balance
forces it anyway).

### 2.3 Colour type `Fin (cycleGraph 6).edgeSet.ncard` (routine, one lemma)

In P the palette is `Fin H.edgeSet.ncard`. For `H = cycleGraph 6` this is equal to `Fin 6` only
propositionally (`Set.ncard` does not reduce). Bridge:

```lean
theorem ncard_edgeSet_cycleGraph_six : (cycleGraph 6).edgeSet.ncard = 6
-- ← coe_edgeFinset, Set.ncard_coe_finset; then sum_degrees_eq_twice_card_edges with
-- cycleGraph_degree_three_le (every degree is 2): 6 * 2 = 2 * card
```

To avoid transporting colourings along `Fin.cast`, prove the equivalence for a variable `m` with a
hypothesis `hm : m = 6`, `subst hm`, and apply it to `m := (cycleGraph 6).edgeSet.ncard`.

### 2.4 Colouring type (P: identical; K: routine)

P and T use the same Mathlib type `SimpleGraph.TopEdgeLabeling`. Its definition is the same at
Mathlib `0df444a` (FC's pin) and at ours (compared file to file: `EdgeLabeling`, `get`, `pullback`,
`labelGraph` unchanged; `mk` re-implemented with the same specification `get_mk`).
K uses its own structure with a junk diagonal. Conversions:

```lean
def ofKK (κ : CompleteEdgeColoring V (Fin 6)) : Colouring V :=
  EdgeLabeling.mk (fun x y _ => κ.color x y) (fun x y _ => κ.color_symm y x)
def toKK [DecidableEq V] (χ : Colouring V) : CompleteEdgeColoring V (Fin 6) :=
  ⟨fun v w => if h : v = w then 0 else χ.get v w h, …⟩
```

Both satisfy `∀ v w (h : v ≠ w), χ.get v w h = κ.color v w`, and balance and rainbow copies only look
at off-diagonal values, so they transfer in both directions.

### 2.5 Rainbow copy of `C₆` (routine)

`cycleGraph 6` has `Adj a b ↔ a - b = 1 ∨ b - a = 1` on `Fin 6` (same definition at both Mathlib
pins). Its edges are exactly `s(i, i+1)`, `i : Fin 6`, and `i ↦ s(i, i+1)` is injective. Three facts,
each by `decide`:

```lean
theorem adj_succ   : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1)
theorem edge_cases : ∀ a b : Fin 6, (cycleGraph 6).Adj a b → ∃ i : Fin 6, s(a, b) = s(i, i + 1)
theorem edge_inj   : ∀ i j : Fin 6, s(i, i + 1) = s(j, j + 1) → i = j
```

- P: `H.Copy ⊤` is an injective homomorphism into the complete graph, which is the same data as
  `Fin 6 ↪ V`; `IsRainbow f.toHom C` is injectivity of the labelling pulled back to `H.edgeSet`, and
  `C.pullback f ⟨s(i,i+1), _⟩ = cycleColour χ f i` holds by `rfl`.

  ```lean
  theorem hasRainbowC6_iff_copy (χ : Colouring V) :
      HasRainbowC6 χ ↔ ∃ f : (cycleGraph 6).Copy (⊤ : SimpleGraph V), IsRainbow f.toHom χ
  ```
  One trap: for `χ : Colouring V`, dot notation `χ.pullback` resolves to `TopEdgeLabeling.pullback`
  (which takes `V' ↪ V`); write `EdgeLabeling.pullback χ f` in the bridge.
- K: "distinct edges get distinct colours", phrased with ordered pairs and an explicit "not the same
  edge" clause. Same content after `adj_cases : Adj a b → b = a + 1 ∨ a = b + 1` and `color_symm`.
- Website: "subgraph isomorphic to `G`", not required to be induced. In `K_n` a (labelled) injective
  map of `C₆` and a subgraph isomorphic to `C₆` exist together; each subgraph corresponds to 12
  embeddings. No difference.

### 2.6 Vertex type

All versions state the result on `Fin n`. Ours has definitions for an arbitrary fintype and the target
on `Fin (6*d+1)`. No bridge is needed.

### 2.7 The resulting bridges

```lean
/-- T ⇔ P : our target is the C₆ instance of the PR-#8423 statement shape. -/
theorem target_iff_hasRainbowProperty :
    (∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6*d+1)), Balanced d χ → HasRainbowC6 χ)
      ↔ HasRainbowProperty (cycleGraph 6)

/-- K ⇔ the all-orders statement in our definitions. -/
theorem cycleSix_iff :
    (∀ k, 1 ≤ k → ∀ κ : CompleteEdgeColoring (Fin (6*k+1)) (Fin 6),
        κ.IsBalanced → HasRainbowCopy (cycleGraph 6) κ)
      ↔ ∀ d ≥ 1, ∀ χ : Colouring (Fin (6*d+1)), Balanced d χ → HasRainbowC6 χ

/-- K from T plus the finitely many small even cases. -/
theorem cycleSix_of_target_of_small (d₀ : ℕ) (hlarge : ∀ d ≥ d₀, …)
    (hsmall : ∀ d, 2 ≤ d → d < d₀ → Even d → …) : K
```

Status of these sketches: `prover/lanes/LFC/BridgeScratch.lean` (265 lines, sha256 `ee5535e5…9733`)
contains them with the public definitions copied verbatim into namespaces `FC` and `KK`, and it
type-checked once at 23:48 against our pin (Lean 4.37.0-rc1, Mathlib `v4.37.0-rc1`) with no errors or
warnings; `#print axioms` gave `[propext, Classical.choice, Quot.sound]` for all three. It is a lane
scratch file: it is not in `lean/`, not in the lakefile, and has **not** been checked at Formal
Conjectures' pin (4.33.1). `Colouring`, `Balanced` etc. there are ours, imported from
`Erdos811.Statement`.

### 2.8 What "discharging the public statement" can mean

- **There is no official `C₆` statement to discharge today.** Neither `main` nor PR #8423 has one.
- In the PR's vocabulary a proof of T gives `HasRainbowProperty (cycleGraph 6)`, i.e. one membership
  fact about `erdos_811.answer 6`. It does not prove `erdos_811` (the classification of all graphs).
  It would be a new `erdos_811.variants.*` entry.
- Formal Conjectures does not import proofs. `PROOFS.md` on `main` says: "For a long proof, prefer an
  external proof and record it with the `formal_proof` attribute", and for such a link reviewers must
  "Check that the linked statement implies the repository statement." (Example on `main`:
  `ErdosProblems/1105.lean` uses `formal_proof using lean4 at "<url>"`.) So the useful artefact on our
  side is a theorem in our repository whose statement is, or visibly implies, the FC-shaped one.
- The draft's `cycle_six` (`answer(sorry) ↔ K`) would be discharged only by K, see 2.1.

## 3. Versions, licences, cost of porting

| | Lean | Mathlib | Licence |
|---|---|---|---|
| Ours (`lean/lean-toolchain`, `lake-manifest.json`) | `v4.37.0-rc1` | `v4.37.0-rc1`, rev `31ce06ea…b8f8` | no `LICENSE` file found at the repository root or in `lean/` |
| Formal Conjectures `main` `7efc6d1` and PR #8423 head | `v4.33.1` | `v4.33.1`, rev `0df444a3…5474` | Apache-2.0 for software, CC-BY 4.0 for other materials (README "Licensing"); "Copyright 2025 The Formal Conjectures Authors" |
| KitaKen1 standalone proof (README) | `4.27.0` | `v4.27.0`, rev `a3a10db0…c900` | Apache-2.0 (`LICENSE`; files carry no header; no `NOTICE` file) |
| KitaKen1 `lean/` lake project ("historical") | `v4.34.0-rc1` | `v4.34.0-rc1`, rev `de5ce8a9…ca11`; requires FC at `205d301d` | same |

(Formal Conjectures also has a branch `v4.34` at Lean `v4.34.0-rc2`; `main` is on `v4.33.1`.)

- **Licence.** Apache-2.0 permits copying, modification and redistribution with attribution: keep
  the copyright and licence notices, include a copy of the licence, and mark changed files. Both
  sources can be reused on those terms. Our repository would need to carry that notice for any copied
  definition, and should choose its own licence before publishing.
- **Statements (cheap).** The PR's two definitions and `IsRainbow` are 3 short definitions on top of
  Mathlib names (`TopEdgeLabeling`, `labelGraph`, `neighborSet`, `Set.ncard`, `Copy`, `cycleGraph`)
  that exist unchanged at our pin: they elaborated verbatim on 4.37.0-rc1. Gap 4.33.1 → 4.37.0-rc1.
- **The clique proof (expensive).** 14,975 lines, about 58 minutes and 3 GB on its own pin; 483
  `set_option maxHeartbeats`, 333 `set_option maxRecDepth`, 653 lines with `decide`, 770 with `simp`.
  The gap is ten minor Lean versions (4.27.0 → 4.37.0-rc1). Heavy `decide`/`simp` proofs with tuned
  heartbeat limits are the kind that break across versions; expect days of repair, not hours. This is
  an estimate from the file's shape; no port was attempted.
- **Definitions do not agree across the two public sources.** The draft uses its own
  `CompleteEdgeColoring` structure and `HasRainbowCopy`; the PR uses Mathlib's `TopEdgeLabeling`,
  `Copy` and FC's `IsRainbow`. They are equivalent (section 2.4, 2.5) but not interchangeable without
  a bridge. The draft's clique theorem is a "arbitrarily large counterexamples" statement, which is
  the negation of the PR's `HasRainbowProperty (⊤ : SimpleGraph (Fin q))` after the same bridge; that
  bridge for cliques was not written or checked here.

## 4. Recommendation

1. **State the final theorem against the "for all large `n ≡ 1 (mod 6)`" reading**, i.e. the
   website's main question at `G = C₆`. Keep `Erdos811.erdos811_C6` as the kernel-facing statement:
   it already uses the Mathlib type that the Formal Conjectures PR uses.
2. **Add, next to it, a corollary in the Formal Conjectures shape**,
   `HasRainbowProperty (cycleGraph 6)`, with the three definitions copied under Apache-2.0
   attribution, proved from `erdos811_C6` by the bridge of 2.7 (about 80 lines; a checked draft is in
   the lane directory). That is the statement a `formal_proof` link would need.
3. **Do not claim the draft's `erdos_811.parts.cycle_six` or the "any `K_{6n+1}`" reading** unless
   every even `d` with `2 ≤ d < d₀` is also proved in Lean. Say "for all sufficiently large" in any
   public text and give `d₀` if explicit.
4. **Clique result: cite only.** It is logically independent of `C₆` (negative results for `K_q`),
   uses different definitions, and is costly to port. Cite Clemen–Wagner and Axenovich–Clemen for the
   mathematics and the repository at commit `08db498` for the formalisation, noting that its
   verification is the author's claim.
5. **Re-check before publishing.** PR #8423 is one day old and unreviewed; its definitions or names
   may change, or a `C₆` variant may be added. Re-fetch `main` and the PR head at release time.

## 5. Not verified

- Issue #956 and the PR #8423 page were read only through a summarising fetch tool (direct GitHub
  HTML and API gave HTTP 403); their text above is paraphrase, and CI status of the PR was not
  visible. The PR's file content itself was read exactly, from git.
- Whether other open pull requests also touch Problem 811: only a search page for "811" was read
  (five results, #8423 the only relevant one).
- The KitaKen1 proof was not compiled; its verification claims are quoted from its README.
- The bridge was checked only at our pin, once, in a scratch file; not at Formal Conjectures' pin.
- The original papers ([Er91], [Er96], [ErTu93]) were not read; the comparison uses the website's
  wording of the problem.
