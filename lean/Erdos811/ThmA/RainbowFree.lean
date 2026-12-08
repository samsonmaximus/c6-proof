/-
TOP_v2 A.3 (exact balance) and A.4 (Lemma A′, type-level rainbow-freeness), for the finite sample
of `Erdos811/ThmA/Sample.lean`: for almost every `y : ι → I`,

* `ae_balanced`:    every word of `fam G y` is balanced   (uses (B2) and the symmetry of `W`);
* `ae_rainbowFree`: `fam G y` is rainbow-free              (uses (B3) and the symmetry of `W`).

The exceptional null sets are those of the source (`y_j ∈ N₂` for some `j`; `h(y) > 0` for some
triple of distinct indices and some bijection), for the finitely many indices of `ι`.
-/
import Erdos811.ThmA.Sample
import Erdos811.ThmA.Trials
import Erdos811.Top.Sanity

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811.ThmA

variable (G : ColourGraphon) {ι : Type*} [Fintype ι]

/-! ### A.3: exact balance -/

/-- TOP_v2 (A.0.1): for a.e. `t` and every colour `a`, `∫ W_a(ξ, t) dξ = 1/6` (from (B2) and the
symmetry of `W`).  The complement of this set of `t` is the null set `N₂` of A.0. -/
theorem ae_integral_col (h2 : G.B2) : ∀ᵐ t : I, ∀ a : Fin 6, ∫ ξ : I, G.W a (ξ, t) = 1 / 6 := by
  rw [ae_all_iff]
  intro a
  filter_upwards [h2 a] with t ht
  rw [← ht]
  exact integral_congr_ae (ae_of_all _ fun ξ => G.symm a ξ t)

variable {G}

/-- TOP_v2 A.3: for a.e. `y`, "every word of the sample is exactly balanced". -/
theorem ae_balanced (hsum : ∀ p, ∑ c, G.W c p = 1) (h2 : G.B2) :
    ∀ᵐ y : ι → I, ∀ w ∈ fam G y, IsBalancedWord (volume : Measure (Row ι)) w := by
  classical
  have h : ∀ᵐ y : ι → I, ∀ j : ι, ∀ a : Fin 6, ∫ ξ : I, G.W a (ξ, y j) = 1 / 6 := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : ι => (volume : Measure I)) j).quasiMeasurePreserving.ae
      (ae_integral_col G h2)
  filter_upwards [h] with y hy
  rintro w ⟨j, rfl⟩
  exact ⟨measurable_word G y j, fun a => by rw [measureReal_word_eq hsum]; exact hy j a⟩

variable (G)

/-! ### A.4: rainbow-freeness -/

/-- TOP_v2 (T2), as a function of the two columns: `tab G a b (s, t) = ∫ W_a(ξ,s) W_b(ξ,t) dξ`,
the table entry `D_{w_i w_j}(a,b)` for `(y_i, y_j) = (s, t)`, `i ≠ j`. -/
noncomputable def tab (a b : Fin 6) (p : I × I) : ℝ := ∫ ξ : I, G.W a (ξ, p.1) * G.W b (ξ, p.2)

/-- TOP_v2 A.4: the change of variables `(x_0,…,x_5) := (ξ_1, y_i, ξ_2, y_j, ξ_3, y_l)`; here
`q = (u, ξ)` with `u = (y_i, y_j, y_l)`. -/
def interleave (q : (Fin 3 → I) × (Fin 3 → I)) : Fin 6 → I :=
  ![q.2 0, q.1 0, q.2 1, q.1 1, q.2 2, q.1 2]

theorem measurePreserving_interleave :
    MeasurePreserving interleave
      ((Measure.pi fun _ : Fin 3 => (volume : Measure I)).prod
        (Measure.pi fun _ : Fin 3 => (volume : Measure I)))
      (Measure.pi fun _ : Fin 6 => (volume : Measure I)) := by
  let e : Fin 6 → Fin 3 ⊕ Fin 3 :=
    ![Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 2]
  have he : Function.Injective e := by decide
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin 3 ⊕ Fin 3 => (volume : Measure I))
  have h2 := measurePreserving_comp_injective (volume : Measure I) he
  have heq : interleave = (fun y : Fin 3 ⊕ Fin 3 → I => y ∘ e) ∘
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 3 ⊕ Fin 3 => I).symm := by
    funext q k
    fin_cases k <;> rfl
  rw [heq]
  exact h2.comp h1

theorem integrable_tdens_integrand (α : Fin 6 → Fin 6) :
    Integrable (fun x : Fin 6 → I => ∏ t : Fin 6, G.W (α t) (x t, x (t + 1))) :=
  integrable_of_unit
    (Finset.measurable_prod _ fun t _ =>
      (G.meas (α t)).comp ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))))
    (fun _ => Finset.prod_nonneg fun _ _ => G.nonneg _ _)
    (fun _ => Finset.prod_le_one₀ (fun _ _ => G.nonneg _ _) fun _ _ => G.le_one _ _)

/-- TOP_v2 A.4, the heart of Lemma A′: for six distinct colours, the function
`h(y) = D_{il}(a,f) · D_{ij}(b,c) · D_{jl}(d,e)` of three columns `u = (y_i, y_j, y_l)` vanishes
almost everywhere.  ("`∫ h dℙ = t_a(W) = 0` by (B3) […] By the symmetry of `W` […]".) -/
theorem ae_tab_prod_eq_zero (h3 : G.B3) {a b c d e f : Fin 6} (hnd : [a, b, c, d, e, f].Nodup) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin 3 => (volume : Measure I)),
      tab G a f (u 0, u 2) * tab G b c (u 0, u 1) * tab G d e (u 1, u 2) = 0 := by
  set α : Fin 6 → Fin 6 := ![a, b, c, d, e, f] with hα_def
  have hα : Function.Bijective α := by
    rw [← Finite.injective_iff_bijective, ← List.nodup_ofFn]
    simpa [α] using hnd
  have h0 : G.tdens α = 0 := (ColourGraphon.b3_iff_bijective G).mp h3 α hα
  unfold ColourGraphon.tdens at h0
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => Finset.prod_nonneg fun t _ => G.nonneg _ _) (integrable_tdens_integrand G α)).mp h0
  rw [volume_pi] at hae
  have hae2 := measurePreserving_interleave.quasiMeasurePreserving.ae hae
  have hae3 := Measure.ae_ae_of_ae_prod hae2
  filter_upwards [hae3] with u hu
  let F : Fin 3 → I → ℝ := ![fun x => G.W a (x, u 0) * G.W f (x, u 2),
    fun x => G.W b (x, u 0) * G.W c (x, u 1), fun x => G.W d (x, u 1) * G.W e (x, u 2)]
  have hprod : ∀ ξ : Fin 3 → I,
      ∏ t : Fin 6, G.W (α t) (interleave (u, ξ) t, interleave (u, ξ) (t + 1)) =
        ∏ k : Fin 3, F k (ξ k) := by
    intro ξ
    rw [Fin.prod_univ_six, Fin.prod_univ_three]
    have e1 : G.W b (u 0, ξ 1) = G.W b (ξ 1, u 0) := G.symm b _ _
    have e2 : G.W d (u 1, ξ 2) = G.W d (ξ 2, u 1) := G.symm d _ _
    have e3 : G.W f (u 2, ξ 0) = G.W f (ξ 0, u 2) := G.symm f _ _
    change G.W a (ξ 0, u 0) * G.W b (u 0, ξ 1) * G.W c (ξ 1, u 1) * G.W d (u 1, ξ 2) *
        G.W e (ξ 2, u 2) * G.W f (u 2, ξ 0) =
      G.W a (ξ 0, u 0) * G.W f (ξ 0, u 2) * (G.W b (ξ 1, u 0) * G.W c (ξ 1, u 1)) *
        (G.W d (ξ 2, u 1) * G.W e (ξ 2, u 2))
    rw [e1, e2, e3]
    ring
  have hI : ∫ ξ : Fin 3 → I, ∏ k : Fin 3, F k (ξ k)
      ∂(Measure.pi fun _ : Fin 3 => (volume : Measure I)) = 0 := by
    have : (fun ξ : Fin 3 → I => ∏ k : Fin 3, F k (ξ k))
        =ᵐ[Measure.pi fun _ : Fin 3 => (volume : Measure I)] fun _ => 0 :=
      hu.mono fun ξ hξ => (hprod ξ).symm.trans hξ
    rw [integral_congr_ae this, integral_zero]
  rw [integral_fintype_prod_eq_prod, Fin.prod_univ_three] at hI
  exact hI

variable {G}

/-- TOP_v2 A.4, **Lemma A′** for the finite sample: for a.e. `y`, the family `fam G y` is
rainbow-free.  Coincident indices are treated as in the source: the table of a word with itself
is diagonal. -/
theorem ae_rainbowFree (hsum : ∀ p, ∑ c, G.W c p = 1) (h3 : G.B3) :
    ∀ᵐ y : ι → I, RainbowFree (volume : Measure (Row ι)) (fam G y) := by
  classical
  have key : ∀ᵐ y : ι → I, ∀ i j l : ι, i ≠ j → i ≠ l → j ≠ l → ∀ a b c d e f : Fin 6,
      [a, b, c, d, e, f].Nodup →
        tab G a f (y i, y l) * tab G b c (y i, y j) * tab G d e (y j, y l) = 0 := by
    simp only [ae_all_iff, Filter.eventually_imp_distrib_left]
    intro i j l hij hil hjl a b c d e f hnd
    have he : Function.Injective (![i, j, l] : Fin 3 → ι) := by
      intro s t hst
      fin_cases s <;> fin_cases t <;> simp_all
    have h := (measurePreserving_comp_injective (volume : Measure I) he).quasiMeasurePreserving.ae
      (ae_tab_prod_eq_zero G h3 hnd)
    rw [volume_pi]
    filter_upwards [h] with y hy
    exact hy
  filter_upwards [key] with y hy
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ s ⟨l, rfl⟩ a b c d e f hnd ⟨h1, h2, h3'⟩
  have hne : a ≠ f ∧ b ≠ c ∧ d ≠ e := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    tauto
  by_cases hil : i = l
  · subst hil
    rw [table_self_of_ne hne.1] at h1
    exact lt_irrefl _ h1
  by_cases hij : i = j
  · subst hij
    rw [table_self_of_ne hne.2.1] at h2
    exact lt_irrefl _ h2
  by_cases hjl : j = l
  · subst hjl
    rw [table_self_of_ne hne.2.2] at h3'
    exact lt_irrefl _ h3'
  rw [table_word hsum y hil] at h1
  rw [table_word hsum y hij] at h2
  rw [table_word hsum y hjl] at h3'
  have h0 := hy i j l hij hil hjl a b c d e f hnd
  have hpos := mul_pos (mul_pos h1 h2) h3'
  simp only [tab] at h0
  linarith

end Erdos811.ThmA
