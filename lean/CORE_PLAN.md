# CORE_PLAN: Theorem A in Lean (`Core` from `Pprime` and `Qdet 𝒢`)

Lane L-LEAN-A, 29 Nov 2026. Source: `prover/proofs/TOP_v2.md` §1.3–1.4, Part A (A.0–A.10), errata 1–7;
referee restatement `prover/lanes/REF_46/REPORT.md` §4. Files: `lean/Erdos811/ThmA/*.lean` (10 files, 2440
lines), namespace `Erdos811` (the statements) and `Erdos811.ThmA` (internals).

**Status: finished.** Every statement below is compiled, with no `sorry`, no `axiom`, no `native_decide`;
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for all of them (`Erdos811/Axioms.lean`).
Nothing of Theorem A remains open. What remains open on the chain are the two inputs themselves, `Pprime` and
`Qdet 𝒢*` (other lanes).

This file was written before the Lean files (plan, §1–§2) and updated at hand-back (statuses, exact statements,
§3 on the departures from the source).

## 0. The result

```lean
def Pprime : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)),
    (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J → Covering μ 6 J →
    (∀ p ∈ J, ∀ q ∈ J, IsSC μ p q) → IsSplitFamily μ J

def Qdet (𝒢 : Set AvgTriple) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)),
    J.Finite → (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J → Covering μ 6 J →
    Averaging μ 𝒢 J → ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q

theorem core_of_Pprime_Qdet (𝒢 : Set AvgTriple) (h𝒢 : 𝒢.Finite) (hκ : ∀ t ∈ 𝒢, 0 < t.κ) :
    Pprime → Qdet 𝒢 → Core

theorem erdos811_C6_of_Pprime_Qdet (𝒢 : Set AvgTriple) (h𝒢 : 𝒢.Finite) (hκ : ∀ t ∈ 𝒢, 0 < t.κ)
    (hP : Pprime) (hQ : Qdet 𝒢) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ
```

`ThmA/Main.lean` checks on the kernel terms that the conclusion of the second theorem is, as an expression, the
type of `erdos811_C6`, and that the first ends in `Pprime → Qdet 𝒢 → Core` with `Core` the constant of
`Top/Defs.lean`.

## 1. Design decisions

### 1.1 A weak law instead of the strong law (change of logical structure)
TOP_v2 works on one row space `Ω′ = [0,1] × [0,1]^ℕ` and one column space `𝒴 = [0,1]^ℕ`, proves "ℙ-almost surely,
for all large m, `J_m(y)` is rainbow-free, 6-covering, 𝒢-averaging" (Borel–Cantelli twice) and closes with
Theorem F′ ("a.s. split for all large m ⟹ W split"; continuity from above and dominated convergence in Step 2).

The Lean proof uses, for each finite index type `ι` (at the end `ι = Fin (m+1)`):
* columns `y : ι → I` with the product measure `volume` on `ι → I` (`Measure.pi`), a probability measure;
* the row space `Row ι = I × (ι → I)` with `volume` (= `volume.prod (Measure.pi …)`), a probability space in
  `Type`;
* words `word G y j (ξ, ζ) = col G (ξ, y j) (ζ j)` and the family `fam G y = Set.range (word G y)`.

Statement proved for the sample (replaces A.3 and Lemmas A′, C′, D′ in their "a.s. for all large m" form):

> the outer measure of `{y : ι → I | ¬ (balanced ∧ rainbow-free ∧ 6-covering ∧ 𝒢-averaging)}` is at most
> `0 + 0 + Σ_{k≤6} m^k 6^{k+1} (5/6)^{m−6} + Σ_{t∈𝒢} m^{k_t} r_t^{m−k_t}`, `m = card ι`, which tends to 0
> (`volume_not_good_le`, `tendsto_bound`).

Closing statement (replaces Theorem F′; `isSplit_of_samples`): if for arbitrarily large `m` the set of
`y : Fin (m+1) → I` whose sample family is **not** split has outer measure `< 1/4`, then `W` is split.

Why this is enough: `Pprime` and `Qdet 𝒢` quantify over all probability spaces, so (PQ) may be applied on a
different row space for each `m` (TOP_v2 A.12.1), and Theorem A needs *one* conclusion "W is split". Steps 1–2 of
F′ only use, for one sample, the identity (T3) for the pairs `(1, j)`. In the weak form: on the event "split"
some 3-set `B` has `(y_j, y_0) ∈ A_B` for all `j ≠ 0` (`mem_AB_of_split`); the probability of that event for a
fixed `B` is at most `Leb{t : φ_B(t) > c} + c^m` for every `c ≥ 0`, where `φ_B(t) = Leb{s : (s,t) ∈ A_B}`
(`volume_EB_le`). If no `(B, t*)` had `φ_B(t*) = 1`, then `Leb{φ_B > 1 − 1/(n+1)} → 0` (continuity from above,
the only limit theorem used), so for a suitable `c < 1` the probability of "split" would be
`≤ 64·(1/256 + c^m) < 1/2` for large `m`, against `> 3/4` (`exists_full_section`). Steps 3–5 are as in the
source (`isSplit_of_full_section`).

What disappears: `[0,1]^ℕ`, `Measure.infinitePi`, Borel–Cantelli, "for all large m" under an a.s. quantifier,
dominated convergence, nestedness of the samples, measurability of the "good" event (outer measure suffices:
`measureReal_union_le` and monotonicity need no measurability).

### 1.2 Everything through one "box" formula
For fixed `ξ` the set of `ζ` with `word j ∈ A j` for all `j` is a product set, so by `Measure.prod_apply` and
`Measure.pi_pi`

  `volume {x | ∀ j, word G y j x ∈ A j} = ∫⁻ ξ, ofReal (∏ j, W_{A j}(ξ, y j))`   (`volume_box`),

with `volume {z | col G p z ∈ A} = ofReal (Σ_{a∈A} W a p)` (`volume_col_mem`). This replaces Lemma A.1, the
induction of Lemma A.2, (T1)–(T3) and Lemma B′.1. The class of a type `τ` of a tuple with repeated indices
`i : Fin k → ι` is the box with `cls i τ j = {a | ∀ l, i l = j → τ l = a}` (all of `Fin 6` off the image of `i`,
empty if `τ` is inconsistent); no reduction to distinct indices is needed.

### 1.3 One lemma for "independent trials"
`trials`: for `S : Finset ι` and `Φ : (ι → I) → Set I` that depends on `y` through `y|_S` only, jointly
measurable, with `volume (Φ y) ≤ c` for all `y`: `volume {y | ∀ j ∉ S, y j ∈ Φ y} ≤ c ^ (card ι − card S)`.
Proof by `measurePreserving_piEquivPiSubtypeProd`, `Measure.prod_apply`, `Measure.pi_pi`. Used three times
(covering, averaging, closing step). Stated with functions of the whole `y` plus a congruence hypothesis, so the
applications never see subtypes.

### 1.4 Other points
* Normalisation (A.0) produces a new `ColourGraphon` (`normalize G`) with `Σ_c W_c = 1` everywhere; afterwards
  every lemma takes `hsum : ∀ p, ∑ c, G.W c p = 1`.
* `col` is an explicit chain of five comparisons with the partial sums `cum G k = Σ_{b<k} W_b`; `{col = a}` is a
  difference of two sets `{z < cum k}` (a complement for `a = 5`).
* Rainbow-freeness: `interleave (u, ξ) = ![ξ 0, u 0, ξ 1, u 1, ξ 2, u 2]` is measure preserving
  `(Fin 3 → I) × (Fin 3 → I) → (Fin 6 → I)`, so (B3) gives, for a.e. `u`, the vanishing of the product of the
  three ξ-integrals (`integral_fintype_prod_eq_prod`); `measurePreserving_comp_injective` ("`y ↦ y ∘ e` is
  measure preserving for injective `e`") transports this to three distinct coordinates of `ι → I`, and gives the
  pair `(x_t, x_{t+1})` in A.0.
* Universe: `Pprime`, `Qdet` quantify over `Ω : Type`. A proof for `Ω : Type*` (as the certificate theorems)
  instantiates to it. `Type` is the weakest choice of hypothesis and the sample spaces live there.
* Side conditions on 𝒢: `𝒢.Finite` and `∀ t ∈ 𝒢, 0 < t.κ`. This is exactly what Lemma D′ needs (the union bound
  over 𝒢; Markov at level `Ḡ + M + κλ`); nothing is asked of `k` or `g`. `κ` is rational as in `AvgTriple`.
* The letter `σ` is a notation of `unitInterval` in Mathlib; types are called `τ` in the Lean files.

### 1.5 What was expected to be hard, and what was
Expected: `trials`, the box formula with repeated indices, the change of variables for (B3), measurability in `y`
of parametrised integrals, Markov and the tail bounds, Step 4 of the closing argument. In the event the only
obstacles were elaboration issues: `volume` on a product over a subtype makes `isDefEq` time out (use
`Measure.pi fun _ => volume` explicitly); `Measurable.comp` against an expected type of the form
`fun s => ∫ …` sends the unifier into the integral (state the composition first with `have h := …`).

## 2. Chain of statements, file by file (all **done**)

Notation: `I = unitInterval`; `hsum : ∀ p, ∑ c, G.W c p = 1`; `Row ι = I × (ι → I)`.

### `ThmA/Inputs.lean` (170 lines) — TOP_v2 §1.4, lines 81–90
* `Pprime`, `Qdet`, `PQ` (definitions, §0); `pq_of_Pprime_Qdet : Pprime → Qdet 𝒢 → PQ 𝒢`.
* Sanity: `IsSplitFamily.isSC` (a split family has all pairs sc: the conclusion of `Qdet` follows from that of
  `Pprime`), `qdet_of_pq`, `Averaging.mono`, `Qdet.mono` (`𝒢 ⊆ 𝒢' → Qdet 𝒢 → Qdet 𝒢'`), `isSplitFamily_empty`,
  `IsBalancedWord.isProbabilityMeasure` (a balanced word forces `μ univ = 1`).
* `qdet_of_no_record`: `Qdet 𝒢` follows if no finite, rainbow-free, 6-covering, 𝒢-averaging family of balanced
  words has a pair of record (`IsRecord`); this is step (a) of Proposition A.8 and the interface to the
  certificate theorems.

### `ThmA/Trials.lean` (154 lines) — A.1 (P1), (P2); the Tonelli step of A.6, A.7
* `measurePreserving_comp_injective (μ) [IsProbabilityMeasure μ] (he : Injective e) :
  MeasurePreserving (fun y : ι → α => y ∘ e) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)`.
* `trials (S : Finset ι) (Φ : (ι → I) → Set I) (hdep : ∀ y y', (∀ j ∈ S, y j = y' j) → Φ y = Φ y')
  (hmeas : MeasurableSet {p : (ι → I) × I | p.2 ∈ Φ p.1}) (c : ℝ≥0∞) (hc : ∀ y, volume (Φ y) ≤ c) :
  volume {y : ι → I | ∀ j, j ∉ S → y j ∈ Φ y} ≤ c ^ (Fintype.card ι - S.card)`; `trials_real`.
* `tendsto_pow_mul_pow_sub : 0 < r → r < 1 → Tendsto (fun m => C * m ^ k * r ^ (m - d)) atTop (𝓝 0)`.

### `ThmA/Normalize.lean` (99 lines) — A.0
* `normalize G : ColourGraphon`; `normalize_sum : ∑ c, (normalize G).W c p = 1`;
  `normalize_B2 : G.B1 → G.B2 → (normalize G).B2`; `normalize_B3 : G.B1 → G.B3 → (normalize G).B3`;
  `isSplit_of_normalize : G.B1 → (normalize G).IsSplit → G.IsSplit`.

### `ThmA/Colour.lean` (224 lines) — A.1, (A.1.1)
* `WS G A p = ∑ a ∈ A, G.W a p` (`W_B`), `WS_compl`, `WS_le_one`, …; `cum`, `col`, `measurable_col`,
  `col_eq_iff`.
* `volume_col_eq hsum p a : volume {z : I | col G p z = a} = ENNReal.ofReal (G.W a p)`;
  `volume_col_mem hsum p A : volume {z : I | col G p z ∈ A} = ENNReal.ofReal (WS G A p)`.

### `ThmA/Sample.lean` (291 lines) — A.1, A.2 (Lemmas A.1, A.2, (T1)–(T3)), B′.1
* `Row`, `word`, `fam`, `measurable_word`, `fam_finite`, `dens G A y ξ = ∏ j, WS G (A j) (ξ, y j)`.
* `volume_box`, `measureReal_box hsum y A :
  volume.real {x : Row ι | ∀ j, word G y j x ∈ A j} = ∫ ξ, dens G A y ξ`.
* `measureReal_word_mem`, `measureReal_word_mem_pair` (`i ≠ j`), `table_word` ((T2)), `measureReal_word_eq`.
* `cls`, `class_eq_box`, `typeMass_word` ((T1) with repetitions), `measureReal_box_inter`,
  `measureReal_class_inter hsum y i τ (hj₀ : ∀ l, i l ≠ j₀) a :
  volume.real {x | (∀ l, word G y (i l) x = τ l) ∧ word G y j₀ x = a} = ∫ ξ, dens G (cls i τ) y ξ * G.W a (ξ, y j₀)`.

### `ThmA/RainbowFree.lean` (176 lines) — A.3, A.4 (Lemma A′)
* `ae_balanced hsum (h2 : G.B2) : ∀ᵐ y : ι → I, ∀ w ∈ fam G y, IsBalancedWord volume w`.
* `measurePreserving_interleave`, `ae_tab_prod_eq_zero (h3 : G.B3) (hnd : [a,b,c,d,e,f].Nodup) :
  ∀ᵐ u ∂(Measure.pi fun _ : Fin 3 => volume), tab G a f (u 0, u 2) * tab G b c (u 0, u 1) * tab G d e (u 1, u 2) = 0`.
* `ae_rainbowFree hsum (h3 : G.B3) : ∀ᵐ y : ι → I, RainbowFree volume (fam G y)`.

### `ThmA/Covering.lean` (254 lines) — A.5 (Lemma B′.2, B′.3), A.6 (Lemma C′)
* `lemmaB_integral`, `lemmaB hm h0 h1 (h2 : G.B2) a (hpos : 0 < ∫ ξ, h ξ) :
  volume.real {t : I | ∫ ξ, h ξ * G.W a (ξ, t) = 0} ≤ 5 / 6` (for measurable `h : I → [0,1]`).
* `covBad`, `volume_covBad_le … ≤ (5/6) ^ (card ι − k)`, `covering_of_notMem_covBad`.
* `volume_not_covering_le hsum h2 d : volume.real {y | ¬ Covering volume d (fam G y)} ≤ covBound d (card ι)`,
  `covBound d m = ∑ k ∈ range (d+1), m^k * 6^(k+1) * (5/6)^(m−d)`, `tendsto_covBound`.

### `ThmA/Averaging.lean` (289 lines) — A.7 (Lemma D′)
* `Gfun`, `Gbar`, `avgG_word`, `avgGBar_word`, `integral_Gfun` (D′ (i)), `abs_Gfun_le`, `volume_Gfun_gt_le`
  (Markov), `avgBad`, `rate`, `volume_avgBad_le`, `averaging_of_notMem_avgBad`.
* `volume_not_averaging_le hsum h2 F hκ :
  volume.real {y | ¬ Averaging volume ↑F (fam G y)} ≤ avgBound F (card ι)`,
  `avgBound F m = ∑ t ∈ F, m^t.k * rate t^(m − t.k)`, `tendsto_avgBound`.

### `ThmA/Closing.lean` (580 lines) — A.9 (Lemma A.9, Theorem F′)
* `dSame` (`δ_B`), `dOpp` (`1 − δ_B`), `AB`, `secMeas`, measurability; `dSame_add_dOpp` (sanity).
* `lemma_A9_same`, `lemma_A9_opp` (Lemma A.9).
* `mem_AB_of_split hsum y j₀ (h : IsSplitFamily volume (fam G y)) :
  ∃ B, B.card = 3 ∧ ∀ j, j ≠ j₀ → (y j, y j₀) ∈ AB G B` (Step 1, one sample).
* `volume_EB_le B j₀ (hc0 : 0 ≤ c) : volume.real {y | ∀ j, j ≠ j₀ → (y j, y j₀) ∈ AB G B} ≤
  volume.real {t | c < secMeas G B t} + c ^ (card ι − 1)` (Step 2).
* `exists_full_section hsum hsamples : ∃ B, B.card = 3 ∧ ∃ t, secMeas G B t = 1` (Step 2).
* `isSplit_of_full_section hsum B hB t ht : G.IsSplit` (Steps 3–5).
* `isSplit_of_samples hsum (hsamples : ∀ M, ∃ m ≥ M, volume.real {y : Fin (m+1) → I |
  ¬ IsSplitFamily volume (fam G y)} < 1 / 4) : G.IsSplit`.

### `ThmA/Main.lean` (203 lines) — A.10
* `volume_not_good_le`, `volume_not_split_le` (under `PQ ↑F`), `tendsto_bound`.
* `exists_admissible_family F hκ`: there is a non-empty finite family of balanced words on a probability space
  that is rainbow-free, 6-covering and `F`-averaging (the hypotheses of `Qdet`, `PQ` are satisfiable).
* `core_of_PQ (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ) (hPQ : PQ ↑F) : Core` (Theorem A).
* `core_of_Pprime_Qdet`, `erdos811_C6_of_Pprime_Qdet` (§0), with the two checks of the statements.

## 3. Where the Lean proof departs from TOP_v2 Part A

| Source | Lean | Reason |
|---|---|---|
| Row space `[0,1] × [0,1]^ℕ`, columns `[0,1]^ℕ`, nested samples `J_m(y)` | for each finite `ι`: `I × (ι → I)`, columns `ι → I`, the family of all `card ι` words | A.12.1; finite products only (`Measure.pi`), no `infinitePi` |
| Lemma A.1, Lemma A.2 (induction on k), (T1)–(T3), Lemma B′.1 | one box formula, `volume_box`, and its specialisations | for fixed ξ the set is a product set |
| distinct indices in A.2, A.6; reduction of repeated tuples to distinct ones | tuples with repetitions throughout, via `cls` | the box of a repeated tuple is still a box |
| Lemmas A′, C′, D′: "a.s., for all large m" (Borel–Cantelli) | `∀ᵐ y` for balance and rainbow-freeness; explicit bounds `covBound`, `avgBound` on the probability of failure for each `m`, tending to 0 | the weak form suffices for Theorem A (§1.1) |
| Lemma D′: `M = max\|g\|`, `1 − p = 2M/(2M+κλ)` | `M = Σ\|g\|`, `rate = (2M+1)/(2M+1+κλ)` | any bound works; `+1` keeps `0 < rate < 1` when `g = 0` |
| Theorem F′: hypothesis "a.s. split for all large m"; Step 1 pigeonhole over infinitely many m; Step 2 limit of `∫ Leb((A_B)_{y_1})^{m−1}` | hypothesis `∀ M, ∃ m ≥ M, ℙ_m{not split} < 1/4`; `volume_EB_le` and continuity from above | §1.1 |
| ten classes `{B, Bᶜ}` | all 3-sets `B` (at most 64 subsets counted) | no need for `δ_{Bᶜ} = δ_B` |
| `τ(y) = 1[δ_B(y,y*) = 1]`, `h = 1_R ⊕ τ`, constant `e` | `T = {y : δ_B(y,y*) = 0}`, `H = {s : s ∈ T ↔ s ∈ R}`, `Leb(H) = 0` or `Leb(Hᶜ) = 0` | same argument in terms of sets |
| `A_B` as pairs `(y_1, y)` | pairs `(y, y_1)` | convenience |

Not formalized because not needed: the a.s. statements on `[0,1]^ℕ`, A.8 (Proposition A.8, about the
certificates), A.11, A.12, A.13, remark (2) of A.9 (`Leb(R) = 1/2`).

## 4. For the lanes that prove the inputs
* `Qdet 𝒢`: use `qdet_of_no_record`; the certificate theorems have `IsRecord μ J u v` as a hypothesis and are
  stated for `Ω : Type*`, which instantiates to `Ω : Type`. `Qdet.mono` allows `𝒢` to be enlarged.
* `core_of_Pprime_Qdet` needs `𝒢.Finite` and `0 < t.κ` for all `t ∈ 𝒢`; for `𝒢*` (triples `(2, g∘ρ, κ)`,
  `AvgTriple.rename`) both are immediate.
