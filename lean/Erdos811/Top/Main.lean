/-
TOP_v2 B.4 (Theorem B1) and B.5 (Theorem B2 = Theorem M), from the two hypotheses `Core` and `LIM`
of `Erdos811/Top/Defs.lean`.

* `near_split_of_Core_LIM` (Theorem B1): `Core → LIM →` for every `ζ > 0` there are `δ > 0` and
  `n₀` such that every balanced colouring of `K_N`, `N ≥ n₀`, with at most `δ N⁶` rainbow 6-cycles
  has a split `(X, A)`, `|A| = 3`, with at most `ζ N²` bad edges;
* `erdos811_C6_of_Core_LIM` (Theorem B2): `Core → LIM →` the statement of `Erdos811.erdos811_C6`.
-/
import Erdos811.Top.Rounding

open Finset Filter Topology MeasureTheory
open scoped unitInterval

namespace Erdos811

/-- **Theorem B1** (TOP_v2 B.4), with Theorem LIM as a hypothesis.  For every `ζ > 0` there are
`δ > 0` and `n₀` such that every balanced 6-colouring `χ` of `K_N` with `N ≥ n₀` and
`r(χ) ≤ δ N⁶` admits `X ⊆ V` and a 3-set `A` with at most `ζ N²` bad edges.

"Balanced" is `∃ d, Balanced d χ`; the bad edges are those of `badGraph χ X A` (Theorem L5). -/
theorem near_split_of_Core_LIM (hCore : Core) (hLIM : LIM) :
    ∀ ζ : ℝ, 0 < ζ → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (N : ℕ) (χ : Colouring (Fin N)),
      n₀ ≤ N → (∃ d, Balanced d χ) → (rainbowCount χ : ℝ) ≤ δ * (N : ℝ) ^ 6 →
      ∃ (X : Finset (Fin N)) (A : Finset (Fin 6)), #A = 3 ∧
        (#(badGraph χ X A).edgeFinset : ℝ) ≤ ζ * (N : ℝ) ^ 2 := by
  intro ζ hζ
  by_contra hcon
  -- "Suppose not.  Then for every n (take δ = 1/(n+1), n₀ = n) there is a balanced χ_n of
  -- K_{N_n}, N_n ≥ n, with r(χ_n) ≤ N_n⁶/(n+1), such that every (X, A) has more than ζ N_n² bad
  -- edges."
  have hneg : ∀ n : ℕ, ∃ (N : ℕ) (χ : Colouring (Fin N)), n ≤ N ∧ (∃ d, Balanced d χ) ∧
      (rainbowCount χ : ℝ) ≤ (1 / ((n : ℝ) + 1)) * (N : ℝ) ^ 6 ∧
      ∀ (X : Finset (Fin N)) (A : Finset (Fin 6)), #A = 3 →
        ζ * (N : ℝ) ^ 2 < (#(badGraph χ X A).edgeFinset : ℝ) := by
    intro n
    by_contra h
    apply hcon
    refine ⟨1 / ((n : ℝ) + 1), by positivity, n, ?_⟩
    intro N χ hN hbal hr
    by_contra h'
    apply h
    refine ⟨N, χ, hN, hbal, hr, ?_⟩
    intro X A hA
    by_contra h''
    exact h' ⟨X, A, hA, not_lt.mp h''⟩
  choose N χ hN hbal hr hbad using hneg
  -- the hypotheses of Theorem LIM
  have hNtop : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hrlim : Tendsto (fun n => (rainbowCount (χ n) : ℝ) / (N n : ℝ) ^ 6) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
      (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rcases Nat.eq_zero_or_pos (N n) with h0 | hpos
    · simp only [h0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero]
      positivity
    · have hpos' : (0 : ℝ) < (N n : ℝ) ^ 6 := by positivity
      rw [div_le_iff₀ hpos']
      exact hr n
  obtain ⟨φ, U, -, hB1, hB2, hB3, hTR⟩ := hLIM N χ hbal hNtop hrlim
  -- Core: U is split w.r.t. a Borel X and a 3-set A
  obtain ⟨X, hX, A, hA, hsplit⟩ := hCore U hB1 hB2 hB3
  -- (TR) with f = 1_X and ε = ζ
  have hf : Measurable (X.indicator (1 : I → ℝ)) := measurable_one.indicator hX
  have hf01 : ∀ t, X.indicator (1 : I → ℝ) t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    by_cases h : t ∈ X <;> simp [h]
  obtain ⟨j₀, hj₀⟩ := hTR _ hf hf01 ζ hζ
  obtain ⟨x, hx, hxA⟩ := hj₀ j₀ le_rfl
  have h1 := hxA A hA
  rw [show U.cost (X.indicator 1) A = 0 from hsplit, sub_zero] at h1
  have h2 : cost (χ (φ j₀)) x A ≤ ζ := (le_abs_self _).trans h1
  -- Lemma B.3
  obtain ⟨X', hX'⟩ := exists_badGraph_le (χ (φ j₀)) A x hx
  have h3 := hbad (φ j₀) X' A hA
  rw [Fintype.card_fin] at hX'
  have h4 : (0 : ℝ) ≤ (N (φ j₀) : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h4]

/-- **Theorem B2 (= Theorem M)** (TOP_v2 B.5), with Theorem LIM as a hypothesis: `Core` and `LIM`
imply Erdős Problem 811 for `C₆`.  The conclusion is the statement of `Erdos811.erdos811_C6`
(`Statement.lean`); see the `example` below. -/
theorem erdos811_C6_of_Core_LIM (hCore : Core) (hLIM : LIM) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ := by
  -- Theorem B1 for ζ = ζ₀ = 10⁻⁵
  obtain ⟨δ, hδ, n₀, h⟩ := near_split_of_Core_LIM hCore hLIM (1 / 100000) (by norm_num)
  refine ⟨max 1000 n₀, fun d hd χ hχ => ?_⟩
  have hd1 : 1000 ≤ d := (le_max_left _ _).trans hd
  have hd2 : n₀ ≤ 6 * d + 1 := by
    have : n₀ ≤ d := (le_max_right _ _).trans hd
    omega
  by_contra hno
  -- r(χ) = 0 ≤ δ N⁶
  have hr : (rainbowCount χ : ℝ) ≤ δ * ((6 * d + 1 : ℕ) : ℝ) ^ 6 := by
    rw [rainbowCount_eq_zero χ hno, Nat.cast_zero]
    positivity
  obtain ⟨X, A, hA, hbad⟩ := h (6 * d + 1) χ hd2 ⟨d, hχ⟩ hr
  -- Theorem L5
  exact hno (L5_real hd1 χ hχ X A hA hbad)

/-- The conclusion of `erdos811_C6_of_Core_LIM` is syntactically the statement of the target
`Erdos811.erdos811_C6` of `Statement.lean`.  (Only the *type* of `erdos811_C6` is used here; the
proof term of this `example` does not mention `erdos811_C6`, which carries a `sorry`.) -/
example (hCore : Core) (hLIM : LIM) : type_of% @erdos811_C6 := erdos811_C6_of_Core_LIM hCore hLIM

/-- The same check with syntactic equality (`=ₛ`) of the target. -/
example (hCore : Core) (hLIM : LIM) : type_of% @erdos811_C6 := by
  guard_target =ₛ
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ
  exact erdos811_C6_of_Core_LIM hCore hLIM

/- The same check on the kernel terms: the type of `erdos811_C6_of_Core_LIM` is
`Core → LIM → T` where `T` is, as an expression, the type of `erdos811_C6`.  (The build fails here
if the two statements ever differ.) -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some target := env.find? ``Erdos811.erdos811_C6 | throwError "erdos811_C6 not found"
  let some thm := env.find? ``Erdos811.erdos811_C6_of_Core_LIM | throwError "theorem not found"
  match thm.type with
  | .forallE _ hC (.forallE _ hL concl _) _ =>
    unless hC == mkConst ``Erdos811.Core do throwError "first hypothesis is not `Core`"
    unless hL == mkConst ``Erdos811.LIM do throwError "second hypothesis is not `LIM`"
    unless concl == target.type do throwError "conclusion differs from the type of erdos811_C6"
    logInfo "erdos811_C6_of_Core_LIM : Core → LIM → (the statement of erdos811_C6), checked"
  | _ => throwError "unexpected shape"

end Erdos811
