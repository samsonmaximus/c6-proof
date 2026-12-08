/-
TOP_v2 A.1–A.2: the sample.  For a finite index type `ι` (the columns) and `y : ι → I`:

* the row space is `Row ι = I × (ι → I)` with `volume` (the product measure `Leb ⊗ Leb^ι`), a
  probability space; a point is `(ξ, ζ)`;
* the words are `word G y j (ξ, ζ) = col G (ξ, y j) (ζ j)`; the sample family is
  `fam G y = Set.range (word G y)`.

(TOP_v2 uses `[0,1] × [0,1]^ℕ` and the first `m` words; by A.12.1 a finite product is enough, and
that is what is used here, with `ι = Fin m` in the end.)

The **box formula** `volume_box` / `measureReal_box`: for sets of colours `A j`,

  `μ′{x : ∀ j, word j x ∈ A j} = ∫ ξ, ∏ j, W_{A j}(ξ, y j)`.

It replaces Lemma A.1, Lemma A.2 (the mixture formula) and (T1)–(T3): for fixed `ξ` the set of `ζ`
is a product set.  Consequences: one word (`measureReal_word_mem`), two words
(`measureReal_word_mem_pair`, `table_word`: (T2)), the class of a type of a tuple with repeated
indices (`typeMass_word`: (T1)) and the same with one more word with a new index
(`measureReal_class_inter`: Lemma B′.1).
-/
import Erdos811.Words
import Erdos811.ThmA.Colour

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811.ThmA

/-- A measurable function with values in `[0,1]` on a finite measure space is integrable. -/
theorem integrable_of_unit {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact h1 x)

variable (G : ColourGraphon) {ι : Type*} [Fintype ι]

/-- TOP_v2 A.1, the rows: `Ω′ = [0,1] × [0,1]^ι`, a point is `(ξ, ζ)`; with `volume`, the product
measure. -/
abbrev Row (ι : Type*) : Type _ := I × (ι → I)

/-- TOP_v2 A.1, the words: `w^y_j(ξ,ζ) := col(ξ, y_j, ζ_j)`. -/
noncomputable def word (y : ι → I) (j : ι) : Row ι → Fin 6 :=
  fun x => col G (x.1, y j) (x.2 j)

/-- TOP_v2 A.1, the sample: `J(y) := {w^y_j : j ∈ ι}`. -/
noncomputable def fam (y : ι → I) : Set (Row ι → Fin 6) := Set.range (word G y)

omit [Fintype ι] in
theorem measurable_word (y : ι → I) (j : ι) : Measurable (word G y j) :=
  (measurable_col G).comp
    ((measurable_fst.prodMk measurable_const).prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem fam_finite (y : ι → I) : (fam G y).Finite := Set.finite_range _

/-! ### The density of a box -/

/-- `dens G A y ξ = ∏ j, W_{A j}(ξ, y j)`: the conditional probability, given `ξ`, that
`word j ∈ A j` for all `j`. -/
noncomputable def dens (A : ι → Finset (Fin 6)) (y : ι → I) (ξ : I) : ℝ :=
  ∏ j, WS G (A j) (ξ, y j)

theorem dens_nonneg (A : ι → Finset (Fin 6)) (y : ι → I) (ξ : I) : 0 ≤ dens G A y ξ :=
  Finset.prod_nonneg fun _ _ => WS_nonneg G _ _

theorem measurable_dens_uncurry (A : ι → Finset (Fin 6)) :
    Measurable fun q : (ι → I) × I => dens G A q.1 q.2 :=
  Finset.measurable_prod _ fun j _ => (measurable_WS G (A j)).comp
    (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))

theorem measurable_dens (A : ι → Finset (Fin 6)) (y : ι → I) : Measurable (dens G A y) :=
  (measurable_dens_uncurry G A).comp (measurable_const.prodMk measurable_id)

variable {G}

section Sum

variable (hsum : ∀ p, ∑ c, G.W c p = 1)
include hsum

theorem dens_le_one (A : ι → Finset (Fin 6)) (y : ι → I) (ξ : I) : dens G A y ξ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => WS_nonneg G _ _) fun _ _ => WS_le_one hsum _ _

theorem integrable_dens (A : ι → Finset (Fin 6)) (y : ι → I) : Integrable (dens G A y) :=
  integrable_of_unit (measurable_dens G A y) (dens_nonneg G A y) (dens_le_one hsum A y)

/-- `dens G A y` depends on `y j` only for the `j` with `A j ≠ univ`. -/
theorem dens_congr (A : ι → Finset (Fin 6)) {y y' : ι → I}
    (h : ∀ j, A j = univ ∨ y j = y' j) : dens G A y = dens G A y' := by
  funext ξ
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [hj, WS_univ hsum, WS_univ hsum]
  · rw [hj]

/-- **The box formula** (replaces TOP_v2 Lemma A.1 and Lemma A.2): for sets of colours `A j`,
`μ′{x : ∀ j, w_j(x) ∈ A_j} = ∫ ∏_j W_{A_j}(ξ, y_j) dξ`. -/
theorem volume_box (y : ι → I) (A : ι → Finset (Fin 6)) :
    (volume : Measure (Row ι)) {x | ∀ j, word G y j x ∈ A j} =
      ∫⁻ ξ : I, ENNReal.ofReal (dens G A y ξ) := by
  have hmeas : MeasurableSet {x : Row ι | ∀ j, word G y j x ∈ A j} := by
    have h : {x : Row ι | ∀ j, word G y j x ∈ A j} =
        ⋂ j, (word G y j) ⁻¹' (A j : Set (Fin 6)) := by
      ext x; simp
    rw [h]
    exact MeasurableSet.iInter fun j => measurable_word G y j (A j).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  refine lintegral_congr fun ξ => ?_
  have hsec : Prod.mk ξ ⁻¹' {x : Row ι | ∀ j, word G y j x ∈ A j} =
      Set.pi Set.univ fun j => {z : I | col G (ξ, y j) z ∈ A j} := by
    ext ζ; simp [word]
  rw [hsec, volume_pi_pi]
  simp only [volume_col_mem G hsum]
  rw [dens, ENNReal.ofReal_prod_of_nonneg fun j _ => WS_nonneg G _ _]

/-- The box formula for real masses. -/
theorem measureReal_box (y : ι → I) (A : ι → Finset (Fin 6)) :
    (volume : Measure (Row ι)).real {x | ∀ j, word G y j x ∈ A j} = ∫ ξ : I, dens G A y ξ := by
  rw [measureReal_def, volume_box hsum,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_dens hsum A y)
      (ae_of_all _ (dens_nonneg G A y)),
    ENNReal.toReal_ofReal (integral_nonneg (dens_nonneg G A y))]

/-! ### One word and two words -/

/-- TOP_v2 (T1) with `k = 1`: `μ′{w_j ∈ B} = ∫ W_B(ξ, y_j) dξ`. -/
theorem measureReal_word_mem [DecidableEq ι] (y : ι → I) (j : ι) (B : Finset (Fin 6)) :
    (volume : Measure (Row ι)).real {x | word G y j x ∈ B} = ∫ ξ : I, WS G B (ξ, y j) := by
  have hset : {x : Row ι | word G y j x ∈ B} =
      {x | ∀ k, word G y k x ∈ Function.update (fun _ => (univ : Finset (Fin 6))) j B k} := by
    ext x
    constructor
    · intro hx k
      by_cases hk : k = j
      · subst hk; simpa using hx
      · simp [Function.update_of_ne hk]
    · intro hx
      simpa using hx j
  rw [hset, measureReal_box hsum]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  unfold dens
  rw [Finset.prod_eq_single j (fun k _ hk => by rw [Function.update_of_ne hk, WS_univ hsum])
    (fun h => absurd (mem_univ j) h)]
  simp

/-- TOP_v2 (T2)/(T3) in general form: for `i ≠ j`,
`μ′{w_i ∈ B, w_j ∈ B′} = ∫ W_B(ξ, y_i) W_{B′}(ξ, y_j) dξ`. -/
theorem measureReal_word_mem_pair [DecidableEq ι] (y : ι → I) {i j : ι} (hij : i ≠ j)
    (B B' : Finset (Fin 6)) :
    (volume : Measure (Row ι)).real {x | word G y i x ∈ B ∧ word G y j x ∈ B'} =
      ∫ ξ : I, WS G B (ξ, y i) * WS G B' (ξ, y j) := by
  set A : ι → Finset (Fin 6) :=
    Function.update (Function.update (fun _ => (univ : Finset (Fin 6))) i B) j B' with hA
  have hAi : A i = B := by
    rw [hA, Function.update_of_ne hij, Function.update_self]
  have hAj : A j = B' := by
    rw [hA, Function.update_self]
  have hAk : ∀ k, k ≠ i → k ≠ j → A k = univ := by
    intro k hki hkj
    rw [hA, Function.update_of_ne hkj, Function.update_of_ne hki]
  have hset : {x : Row ι | word G y i x ∈ B ∧ word G y j x ∈ B'} =
      {x | ∀ k, word G y k x ∈ A k} := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩ k
      by_cases hki : k = i
      · subst hki; rw [hAi]; exact hx1
      · by_cases hkj : k = j
        · subst hkj; rw [hAj]; exact hx2
        · rw [hAk k hki hkj]; exact mem_univ _
    · intro hx
      have h1 := hx i
      have h2 := hx j
      rw [hAi] at h1
      rw [hAj] at h2
      exact ⟨h1, h2⟩
  rw [hset, measureReal_box hsum]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  unfold dens
  rw [Finset.prod_eq_mul i j hij
    (fun k _ hk => by rw [hAk k hk.1 hk.2, WS_univ hsum])
    (fun h => absurd (mem_univ i) h) (fun h => absurd (mem_univ j) h), hAi, hAj]

/-- TOP_v2 (T2): "For `i ≠ j`: `D_{w_i w_j}(a,b) = ∫ W_a(ξ,y_i) W_b(ξ,y_j) dξ`." -/
theorem table_word [DecidableEq ι] (y : ι → I) {i j : ι} (hij : i ≠ j) (a b : Fin 6) :
    table (volume : Measure (Row ι)) (word G y i) (word G y j) a b =
      ∫ ξ : I, G.W a (ξ, y i) * G.W b (ξ, y j) := by
  have h := measureReal_word_mem_pair hsum y hij {a} {b}
  simp only [mem_singleton, WS_singleton] at h
  exact h

/-- TOP_v2 A.3 (first half): `μ′{w_j = a} = ∫ W_a(ξ, y_j) dξ`. -/
theorem measureReal_word_eq [DecidableEq ι] (y : ι → I) (j : ι) (a : Fin 6) :
    (volume : Measure (Row ι)).real (word G y j ⁻¹' {a}) = ∫ ξ : I, G.W a (ξ, y j) := by
  have h := measureReal_word_mem hsum y j {a}
  simp only [mem_singleton, WS_singleton] at h
  exact h

/-! ### Type classes of tuples (repetitions allowed)

A type is written `τ` here (`σ` in the sources): `σ` is the notation of `unitInterval.symm`. -/

/-- For a tuple of indices `i : Fin k → ι` (repetitions allowed) and a type `τ`: the set of
colours that the word with index `j` may take on the class of `τ`.  It is all of `Fin 6` if `j`
is not among the `i l`, the singleton `{τ l}` if `j = i l` and `τ` is consistent at `j`, and
empty if `τ l ≠ τ l'` for some `i l = i l' = j`. -/
def cls [DecidableEq ι] {k : ℕ} (i : Fin k → ι) (τ : Fin k → Fin 6) (j : ι) : Finset (Fin 6) :=
  univ.filter fun a => ∀ l, i l = j → τ l = a

omit [Fintype ι] hsum in
theorem cls_of_notMem [DecidableEq ι] {k : ℕ} (i : Fin k → ι) (τ : Fin k → Fin 6) {j : ι}
    (hj : ∀ l, i l ≠ j) : cls i τ j = univ := by
  ext a
  simp only [cls, mem_filter, mem_univ, true_and, iff_true]
  exact fun l hl => absurd hl (hj l)

omit [Fintype ι] hsum in
/-- The class of a type `τ` of the tuple `(w_{i l})_l` is a box. -/
theorem class_eq_box [DecidableEq ι] (y : ι → I) {k : ℕ} (i : Fin k → ι) (τ : Fin k → Fin 6) :
    {x : Row ι | ∀ l, word G y (i l) x = τ l} = {x | ∀ j, word G y j x ∈ cls i τ j} := by
  ext x
  simp only [Set.mem_ofPred_eq, cls, mem_filter, mem_univ, true_and]
  constructor
  · intro h j l hl
    rw [← hl]
    exact (h l).symm
  · intro h l
    exact (h (i l) l rfl).symm

/-- TOP_v2 (T1), for tuples with repetitions: the mass of the class of `τ` in
`(w_{i_1},…,w_{i_k})` is `∫ ∏_j W_{A_j}(ξ, y_j) dξ` with `A = cls i τ`. -/
theorem typeMass_word [DecidableEq ι] (y : ι → I) {k : ℕ} (i : Fin k → ι) (τ : Fin k → Fin 6) :
    typeMass (volume : Measure (Row ι)) (fun l => word G y (i l)) τ =
      ∫ ξ : I, dens G (cls i τ) y ξ := by
  unfold typeMass
  rw [class_eq_box, measureReal_box hsum]

/-- TOP_v2 Lemma B′.1 for type classes: for a box `A` that does not constrain the word with index
`j₀` (`A j₀ = univ`) and a colour `a`,
`μ′({x : ∀ j, w_j ∈ A_j} ∩ {w_{j₀} = a}) = ∫ (∏_j W_{A_j}(ξ, y_j)) W_a(ξ, y_{j₀}) dξ`. -/
theorem measureReal_box_inter [DecidableEq ι] (y : ι → I) (A : ι → Finset (Fin 6)) {j₀ : ι}
    (hj₀ : A j₀ = univ) (a : Fin 6) :
    (volume : Measure (Row ι)).real {x | (∀ j, word G y j x ∈ A j) ∧ word G y j₀ x = a} =
      ∫ ξ : I, dens G A y ξ * G.W a (ξ, y j₀) := by
  have hset : {x : Row ι | (∀ j, word G y j x ∈ A j) ∧ word G y j₀ x = a} =
      {x | ∀ j, word G y j x ∈ Function.update A j₀ {a} j} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = j₀
      · subst hj; simpa using h2
      · rw [Function.update_of_ne hj]; exact h1 j
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = j₀
        · subst hj; rw [hj₀]; exact mem_univ _
        · have := h j
          rwa [Function.update_of_ne hj] at this
      · simpa using h j₀
  rw [hset, measureReal_box hsum]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  unfold dens
  dsimp only
  rw [← Finset.mul_prod_erase univ _ (mem_univ j₀),
    ← Finset.mul_prod_erase univ (fun j => WS G (A j) (ξ, y j)) (mem_univ j₀)]
  simp only [Function.update_self, WS_singleton, hj₀, WS_univ hsum, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The same for the class of a type `τ` of a tuple and a word with a new index `j₀`:
`ν_{(P, w_{j₀})}(τ, a) = ∫ (∏_j W_{A_j}(ξ, y_j)) W_a(ξ, y_{j₀}) dξ`. -/
theorem measureReal_class_inter [DecidableEq ι] (y : ι → I) {k : ℕ} (i : Fin k → ι)
    (τ : Fin k → Fin 6) {j₀ : ι} (hj₀ : ∀ l, i l ≠ j₀) (a : Fin 6) :
    (volume : Measure (Row ι)).real
        {x | (∀ l, word G y (i l) x = τ l) ∧ word G y j₀ x = a} =
      ∫ ξ : I, dens G (cls i τ) y ξ * G.W a (ξ, y j₀) := by
  have hset : {x : Row ι | (∀ l, word G y (i l) x = τ l) ∧ word G y j₀ x = a} =
      {x | (∀ j, word G y j x ∈ cls i τ j) ∧ word G y j₀ x = a} := by
    have h := class_eq_box (G := G) y i τ
    ext x
    have hx : x ∈ {x : Row ι | ∀ l, word G y (i l) x = τ l} ↔
        x ∈ {x | ∀ j, word G y j x ∈ cls i τ j} := by rw [h]
    exact and_congr_left fun _ => hx
  rw [hset, measureReal_box_inter hsum y _ (cls_of_notMem i τ hj₀)]

end Sum

end Erdos811.ThmA
