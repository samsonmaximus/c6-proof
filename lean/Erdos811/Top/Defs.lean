/-
The top of the chain (`prover/proofs/TOP_v2.md`, §1 and B.2): definitions.

This file is the interface between three pieces of work:
* `Core` (TOP_v2 §1.2): every colour-graphon with (B1)–(B3) is split;
* `LIM` (TOP_v2 B.2): the compactness statement "Theorem LIM";
* `Erdos811/Top/Main.lean`: `Core → LIM → ` the statement of `Erdos811.erdos811_C6`.

It imports only `Erdos811/Statement.lean` (`Colouring`, `Balanced`, `HasRainbowC6`).

Design choices (each is discussed at the definition):
* the ground space of a colour-graphon is Mathlib's `unitInterval` (the *type* `[0,1]`), with the
  measure `volume` of `Mathlib/MeasureTheory/Constructions/UnitInterval.lean` (Lebesgue measure
  restricted to `[0,1]`, a probability measure).  So a colour-graphon has no junk values outside
  `[0,1]²`, and all integrals are integrals over a probability space;
* `W c` is a function on `unitInterval × unitInterval` (as proposed in `lean/BLUEPRINT.md`, node M1);
  "Borel" is `Measurable` for the product σ-algebra, which is the Borel σ-algebra of `[0,1]²`;
* the bijections `a : Z_6 → [6]` of (B3) are `Equiv.Perm (Fin 6)`; indices of closed walks are in
  `Fin 6`, where `t + 1` is addition mod 6 (as in `cycleColour` of `Statement.lean`);
* finite vertex sets in `LIM` are `Fin (N n)`.
-/
import Erdos811.Statement

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811

/-! ### §1.1: the functions `q^A_c` -/

/-- TOP_v2 §1.1: `q^A_c(s,t) := s(1−t) + (1−s)t` if `c ∈ A`, and `:= st + (1−s)(1−t)` if `c ∉ A`.
(In the source `A` is a 3-set; the formula makes sense for every set of colours.) -/
def q (A : Finset (Fin 6)) (c : Fin 6) (s t : ℝ) : ℝ :=
  if c ∈ A then s * (1 - t) + (1 - s) * t else s * t + (1 - s) * (1 - t)

theorem q_of_mem {A : Finset (Fin 6)} {c : Fin 6} (h : c ∈ A) (s t : ℝ) :
    q A c s t = s * (1 - t) + (1 - s) * t := by simp [q, h]

theorem q_of_not_mem {A : Finset (Fin 6)} {c : Fin 6} (h : c ∉ A) (s t : ℝ) :
    q A c s t = s * t + (1 - s) * (1 - t) := by simp [q, h]

/-- TOP_v2 §1.1: "`q^A_c` takes values in [0,1]" (lower bound). -/
theorem q_nonneg (A : Finset (Fin 6)) (c : Fin 6) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ q A c s t := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  unfold q
  split_ifs <;> nlinarith [mul_nonneg hs0 ht0, mul_nonneg hs0 (sub_nonneg.mpr ht1),
    mul_nonneg (sub_nonneg.mpr hs1) ht0, mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)]

/-- TOP_v2 §1.1: "`q^A_c` takes values in [0,1]" (upper bound). -/
theorem q_le_one (A : Finset (Fin 6)) (c : Fin 6) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : q A c s t ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  unfold q
  split_ifs <;> nlinarith [mul_nonneg hs0 ht0, mul_nonneg hs0 (sub_nonneg.mpr ht1),
    mul_nonneg (sub_nonneg.mpr hs1) ht0, mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)]

/-- TOP_v2 §1.1: `q^A_c` is affine in `s` for fixed `t`. -/
theorem q_affine_left (A : Finset (Fin 6)) (c : Fin 6) (s t : ℝ) :
    q A c s t = (1 - s) * q A c 0 t + s * q A c 1 t := by
  unfold q; split_ifs <;> ring

/-- TOP_v2 §1.1: `q^A_c` is affine in `t` for fixed `s`. -/
theorem q_affine_right (A : Finset (Fin 6)) (c : Fin 6) (s t : ℝ) :
    q A c s t = (1 - t) * q A c s 0 + t * q A c s 1 := by
  unfold q; split_ifs <;> ring

theorem q_symm (A : Finset (Fin 6)) (c : Fin 6) (s t : ℝ) : q A c s t = q A c t s := by
  unfold q; split_ifs <;> ring

/-- TOP_v2 §1.1: "for `s,t ∈ {0,1}` it is `[s ≠ t]` if `c ∈ A` and `[s = t]` if `c ∉ A`".  Here
`s = [P]`, `t = [Q]` for two propositions `P`, `Q`; the value is `1` exactly if
(`c ∈ A` and exactly one of `P`, `Q` holds) or (`c ∉ A` and both or neither hold). -/
theorem q_ite (A : Finset (Fin 6)) (c : Fin 6) (P Q : Prop) [Decidable P] [Decidable Q] :
    q A c (if P then 1 else 0) (if Q then 1 else 0) = if (c ∈ A ↔ ¬ (P ↔ Q)) then 1 else 0 := by
  by_cases hc : c ∈ A <;> by_cases hP : P <;> by_cases hQ : Q <;> simp [q, hc, hP, hQ]

/-! ### §1.2: colour-graphons, (B1)–(B3), cost, split, Core -/

/-- TOP_v2 §1.2: a **colour-graphon** is `W = (W_c)_{c∈[6]}` with each `W_c : [0,1]² → [0,1]` Borel
and symmetric (`W_c(x,y) = W_c(y,x)` for all `x, y`).

`[0,1]` is the type `unitInterval` (notation `I`) with its measure `volume` (Lebesgue measure on
`[0,1]`).  `W c` is real-valued with the two bounds as fields.  `Measurable (W c)` refers to the
product σ-algebra on `I × I`, which is its Borel σ-algebra (`I` is second countable). -/
structure ColourGraphon where
  /-- the six functions `W_c`, on pairs `(x, y)` -/
  W : Fin 6 → I × I → ℝ
  meas : ∀ c, Measurable (W c)
  symm : ∀ c x y, W c (x, y) = W c (y, x)
  nonneg : ∀ c p, 0 ≤ W c p
  le_one : ∀ c p, W c p ≤ 1

namespace ColourGraphon

/-- TOP_v2 §1.2 **(B1)**: `Σ_c W_c = 1` `Leb²`-a.e. -/
def B1 (G : ColourGraphon) : Prop :=
  ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)), ∑ c, G.W c p = 1

/-- TOP_v2 §1.2 **(B2)**: for every `c`: `∫ W_c(x,y) dy = 1/6` for `Leb`-a.e. `x`. -/
def B2 (G : ColourGraphon) : Prop :=
  ∀ c, ∀ᵐ x : I, ∫ y : I, G.W c (x, y) = 1 / 6

/-- TOP_v2 §1.2: `t_a(W) := ∫_{[0,1]^6} Π_{t∈Z_6} W_{a_t}(x_t, x_{t+1}) dx`, the density of the
closed 6-walk with colour pattern `a`.  The integral is over `Fin 6 → I` with the product measure
(`volume` of `MeasureSpace.pi`); `t + 1` is addition in `Fin 6`, i.e. mod 6. -/
noncomputable def tdens (G : ColourGraphon) (a : Fin 6 → Fin 6) : ℝ :=
  ∫ x : Fin 6 → I, ∏ t : Fin 6, G.W (a t) (x t, x (t + 1))

/-- TOP_v2 §1.2 **(B3)**: for every bijection `a : Z_6 → [6]`: `t_a(W) = 0`. -/
def B3 (G : ColourGraphon) : Prop :=
  ∀ a : Equiv.Perm (Fin 6), G.tdens a = 0

/-- TOP_v2 §1.2: for Borel `f : [0,1] → [0,1]` and a 3-set `A`,
`cost_W(f; A) := Σ_c ∫ W_c(x,y) q^A_c(f(x), f(y)) dx dy`.

The integral is over `I × I` with the product measure.  The definition is stated for every
`f : I → ℝ` and every `A`; it is the quantity of the source when `f` is measurable with values in
`[0,1]` (then the integrand is measurable with values in `[0,1]`, and the integral equals the
iterated integral: `cost_eq_iterated` in `Top/Sanity.lean`). -/
noncomputable def cost (G : ColourGraphon) (f : I → ℝ) (A : Finset (Fin 6)) : ℝ :=
  ∑ c, ∫ p, G.W c p * q A c (f p.1) (f p.2) ∂((volume : Measure I).prod (volume : Measure I))

/-- TOP_v2 §1.2: `W` is **split** w.r.t. `(X, A)` if `cost_W(1_X; A) = 0`.
(`X.indicator 1` is the function `1_X : I → ℝ`.)  The a.e. form, "`W_c` vanishes a.e. on `D_c`", is
`isSplitWrt_iff_ae` in `Top/Sanity.lean`. -/
def IsSplitWrt (G : ColourGraphon) (X : Set I) (A : Finset (Fin 6)) : Prop :=
  G.cost (X.indicator 1) A = 0

/-- TOP_v2 §1.2: `W` is **split** if it is split w.r.t. some Borel `X` and some 3-set `A`. -/
def IsSplit (G : ColourGraphon) : Prop :=
  ∃ X : Set I, MeasurableSet X ∧ ∃ A : Finset (Fin 6), #A = 3 ∧ G.IsSplitWrt X A

end ColourGraphon

/-- TOP_v2 §1.2, **Core**: every colour-graphon satisfying (B1)–(B3) is split. -/
def Core : Prop :=
  ∀ G : ColourGraphon, G.B1 → G.B2 → G.B3 → G.IsSplit

/-! ### §1.5: finite colourings -/

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The 0/1 vector `1_X ∈ [0,1]^V` of a set `X` of vertices. -/
def indVec (X : Finset V) : V → ℝ := fun v => if v ∈ X then 1 else 0

omit [Fintype V] in
theorem indVec_mem_Icc (X : Finset V) (v : V) : indVec X v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold indVec; split_ifs <;> simp

omit [Fintype V] in
theorem indVec_eq_indicator (X : Finset V) : indVec X = (X : Set V).indicator 1 := by
  funext v
  by_cases h : v ∈ X <;> simp [indVec, h]

/-- TOP_v2 §1.5: for `x ∈ [0,1]^V`,
`cost_χ(x; A) := N^{-2} Σ_{(i,j) ∈ V², i≠j} q^A_{χ(ij)}(x_i, x_j)`, `N = |V|`.
(Stated for every `x : V → ℝ` and every set `A` of colours.) -/
noncomputable def cost (χ : Colouring V) (x : V → ℝ) (A : Finset (Fin 6)) : ℝ :=
  ((Fintype.card V : ℝ) ^ 2)⁻¹ *
    ∑ i, ∑ j, if h : i ≠ j then q A (χ.get i j h) (x i) (x j) else 0

/-- TOP_v2 §1.5: the tuples counted by `t_a(χ)`, i.e. the closed 6-walks with colour pattern `a`:
`(i_t)_{t∈Z_6} ∈ V^6` with `i_t ≠ i_{t+1}` and `χ(i_t i_{t+1}) = a_t` for all `t`.  (In the source
`a` is a bijection; the definition makes sense for every `a : Fin 6 → Fin 6`.) -/
def walks (χ : Colouring V) (a : Fin 6 → Fin 6) : Finset (Fin 6 → V) :=
  univ.filter fun i => ∀ t, ∃ h : i t ≠ i (t + 1), χ.get (i t) (i (t + 1)) h = a t

/-- TOP_v2 §1.5: `t_a(χ) := N^{-6} · #{ (i_t)_{t∈Z_6} ∈ V^6 : i_t ≠ i_{t+1} and
χ(i_t i_{t+1}) = a_t for all t }`. -/
noncomputable def tdens (χ : Colouring V) (a : Fin 6 → Fin 6) : ℝ :=
  (#(walks χ a) : ℝ) / (Fintype.card V : ℝ) ^ 6

theorem mem_walks (χ : Colouring V) (a : Fin 6 → Fin 6) (i : Fin 6 → V) :
    i ∈ walks χ a ↔ ∀ t, ∃ h : i t ≠ i (t + 1), χ.get (i t) (i (t + 1)) h = a t := by
  simp [walks]

/-- The set of edges `f i — f (i+1)`, `i ∈ Z_6`, of the 6-cycle through `f 0, …, f 5`. -/
def cycleEdges (f : Fin 6 ↪ V) : Finset (Sym2 V) :=
  univ.image fun i : Fin 6 => s(f i, f (i + 1))

/-- The injective maps `f : Fin 6 ↪ V` whose 6-cycle is rainbow (the witnesses of
`HasRainbowC6 χ`).  A rainbow 6-cycle (as a subgraph) arises from several such `f` (its rotations
and reflections, 12 maps); this multiplicity is not proved in this project and nothing depends on
it: `rainbowCount` below counts edge sets, not maps. -/
noncomputable def rainbowEmb (χ : Colouring V) : Finset (Fin 6 ↪ V) :=
  univ.filter fun f => Function.Injective (cycleColour χ f)

/-- TOP_v2 §1.5: "A rainbow C6 is a 6-cycle (a subgraph) of `K_N` whose six edges have six distinct
colours; `r(χ)` is their number."

Convention: a 6-cycle is a *subgraph*, so it is identified with its set of six edges; the cyclic
sequences `f 0, …, f 5` that differ by a rotation or a reflection give the same cycle and are
counted once.  `rainbowCount χ` is the number of distinct edge sets `cycleEdges f` of rainbow
`f`. -/
noncomputable def rainbowCount (χ : Colouring V) : ℕ :=
  #((rainbowEmb χ).image cycleEdges)

omit [DecidableEq V] in
theorem mem_rainbowEmb (χ : Colouring V) (f : Fin 6 ↪ V) :
    f ∈ rainbowEmb χ ↔ Function.Injective (cycleColour χ f) := by
  simp [rainbowEmb]

/-- `r(χ) = 0` iff `χ` has no rainbow 6-cycle in the sense of `Statement.lean`. -/
theorem rainbowCount_eq_zero_iff (χ : Colouring V) : rainbowCount χ = 0 ↔ ¬ HasRainbowC6 χ := by
  unfold rainbowCount HasRainbowC6
  rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_rainbowEmb, not_exists]

theorem rainbowCount_eq_zero (χ : Colouring V) (h : ¬ HasRainbowC6 χ) : rainbowCount χ = 0 :=
  (rainbowCount_eq_zero_iff χ).mpr h

theorem rainbowCount_pos_iff (χ : Colouring V) : 0 < rainbowCount χ ↔ HasRainbowC6 χ := by
  rw [Nat.pos_iff_ne_zero, Ne, rainbowCount_eq_zero_iff, not_not]

/-- `r(χ)` is at most the number of rainbow injective 6-tuples. -/
theorem rainbowCount_le_card_rainbowEmb (χ : Colouring V) : rainbowCount χ ≤ #(rainbowEmb χ) :=
  Finset.card_image_le

end Finite

/-! ### B.2: Theorem LIM -/

open Filter Topology in
/-- TOP_v2 B.2, **Theorem LIM** (as a proposition).

*Let `(χ_n)` be balanced 6-colourings of `K_{N_n}` with `N_n → ∞` and `r(χ_n)/N_n^6 → 0`.  Then
there are `n_1 < n_2 < …` and a colour-graphon `U` such that `U` satisfies (B1), (B2), (B3), and
(TR) for every Borel `f : [0,1] → [0,1]` and every `ε > 0` there is `j_0` such that for every
`j ≥ j_0` there is `x ∈ [0,1]^{V_{n_j}}` with `|cost_{χ_{n_j}}(x; A) − cost_U(f; A)| ≤ ε` for every
3-set `A`.*

Formalization:
* the sequence is indexed by `n : ℕ`; the vertex set of `χ n` is `Fin (N n)`;
* "balanced" (TOP_v2 §1.5: every vertex meets exactly `d` edges of each colour, for some `d`) is
  `∃ d, Balanced d (χ n)`;
* the subsequence `n_1 < n_2 < …` is a strictly monotone `φ : ℕ → ℕ`;
* `f : I → ℝ` is measurable with values in `[0,1]`; `x : Fin (N (φ j)) → ℝ` has values in `[0,1]`;
* the same `x` serves all 3-sets `A` (the quantifier `∀ A` is inside `∃ x`), as in the source. -/
def LIM : Prop :=
  ∀ (N : ℕ → ℕ) (χ : ∀ n, Colouring (Fin (N n))),
    (∀ n, ∃ d, Balanced d (χ n)) →
    Tendsto N atTop atTop →
    Tendsto (fun n => (rainbowCount (χ n) : ℝ) / (N n : ℝ) ^ 6) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (U : ColourGraphon), StrictMono φ ∧ U.B1 ∧ U.B2 ∧ U.B3 ∧
      ∀ f : I → ℝ, Measurable f → (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) → ∀ ε : ℝ, 0 < ε →
        ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ x : Fin (N (φ j)) → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ A : Finset (Fin 6), #A = 3 → |cost (χ (φ j)) x A - U.cost f A| ≤ ε

end Erdos811
