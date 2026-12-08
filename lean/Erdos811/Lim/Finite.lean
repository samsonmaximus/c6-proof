/-
TOP_v2 Part C, section C.2 (and steps (1)–(3) of (B3) in C.4): the nested labellings obtained by
iterating Lemma C.1, the subsequence along which all statistics converge, and the limit
identities (c′), (d′), (e′).

Result: `finite_side`.  Under the hypotheses of Theorem LIM there are a subsequence `φ` and a
`LimSys bseq` (the limit statistics) such that the statistics of the labellings `lab (χ (φ j))`
converge to it and `T_{a,k+1} ≤ 6/(k+1)` for every injective `a`.
-/
import Erdos811.Lim.Labels
import Erdos811.Top.DegenerateWalks

open Finset Filter Topology

namespace Erdos811.Lim

/-! ### The labellings -/

/-- The number of digits of `Bool × Bool` added at step `k` (Lemma C.1 with `ε = 1/(k+1)`). -/
theorem six_le (k : ℕ) : (6 : ℝ) ≤ ((6 * (k + 1) ^ 2 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 := by
  have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  field_simp
  exact le_refl _

/-- The branching numbers: `b_k` is the number of labels added at step `k`
(the source's `b_{k+1} = 4^{6(k+1)²}`; the value is not used). -/
noncomputable def bseq (k : ℕ) : ℕ := Fintype.card (Fin (6 * (k + 1) ^ 2) → Bool × Bool)

theorem bseq_pos (k : ℕ) : 0 < bseq k := Fintype.card_pos

section Labelling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The refinement given by Lemma C.1 with `ε = 1/(k+1)` for a labelling `ℓ0` of level `k`. -/
noncomputable def digitAux (χ : Colouring V) (k : ℕ) (ℓ0 : V → Lab bseq k) :
    V → (Fin (6 * (k + 1) ^ 2) → Bool × Bool) :=
  Classical.choose (weak_regularity (adj χ) (adj_mem_Icc χ) (ε := 1 / ((k : ℝ) + 1))
    (by positivity) (six_le k) (Lab bseq k) ℓ0)

theorem digitAux_spec (χ : Colouring V) (k : ℕ) (ℓ0 : V → Lab bseq k) (c : Fin 6) :
    CutLE (fun i j => adj χ c i j - step (adj χ c) (fun v => (ℓ0 v, digitAux χ k ℓ0 v)) i j)
      (1 / ((k : ℝ) + 1)) :=
  Classical.choose_spec (weak_regularity (adj χ) (adj_mem_Icc χ) (ε := 1 / ((k : ℝ) + 1))
    (by positivity) (six_le k) (Lab bseq k) ℓ0) c

/-- Digit `k` of the label of a vertex: Lemma C.1 applied to the labelling by the digits `< k`. -/
noncomputable def digit (χ : Colouring V) : (k : ℕ) → V → Fin (bseq k)
  | k => fun v => Fintype.equivFin _ (digitAux χ k (fun w (i : Fin k) => digit χ i w) v)

/-- TOP_v2 C.2: the nested labellings `ℓ_{n,k} = trunc k ∘ lab χ_n`. -/
noncomputable def lab (χ : Colouring V) (v : V) : Dig bseq := fun i => digit χ i v

theorem lab_apply (χ : Colouring V) (k : ℕ) (v : V) :
    lab χ v k = Fintype.equivFin _ (digitAux χ k (fun w => trunc k (lab χ w)) v) := by
  unfold lab
  rw [digit]
  rfl

/-- TOP_v2 (C.2.1): `max_c ‖A_c − (A_c)_{ℓ_{k+1}}‖_□ ≤ 1/(k+1)`. -/
theorem lab_regular (χ : Colouring V) (k : ℕ) (c : Fin 6) :
    CutLE (fun i j => adj χ c i j - step (adj χ c) (fun v => trunc (k + 1) (lab χ v)) i j)
      (1 / ((k : ℝ) + 1)) := by
  have hspec := digitAux_spec χ k (fun w => trunc k (lab χ w)) c
  rw [step_congr (adj χ c) (ℓ := fun v => trunc (k + 1) (lab χ v))
    (ℓ' := fun v => (trunc k (lab χ v), digitAux χ k (fun w => trunc k (lab χ w)) v))
    (fun v w => by
      rw [trunc_succ_eq_iff, Prod.mk.injEq, lab_apply, lab_apply]
      exact and_congr Iff.rfl (Fintype.equivFin _).apply_eq_iff_eq)]
  exact hspec

/-- (B3)(1),(2) of C.4, finite: `t_a` of the steppings is at most `6/(k+1) + 3/N + r(χ)/N⁶`
(Lemma C.3, (C.2.1), (e) and Lemma B.1). -/
theorem Tsum_fin_le [Nonempty V] (χ : Colouring V) {a : Fin 6 → Fin 6} (ha : Function.Injective a)
    (k : ℕ) :
    Tsum (αfin (lab χ) (k + 1)) (mfin χ (lab χ) (k + 1)) a ≤
      6 / ((k : ℝ) + 1) + 3 / (Fintype.card V : ℝ) +
        (rainbowCount χ : ℝ) / (Fintype.card V : ℝ) ^ 6 := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc := counting (fun t => adj χ (a t))
    (fun t => step (adj χ (a t)) (fun v => trunc (k + 1) (lab χ v)))
    (fun t i j => adj_mem_Icc χ (a t) i j)
    (fun t i j => step_mem_Icc (adj_mem_Icc χ (a t)) _ i j)
    (fun _ => 1 / ((k : ℝ) + 1)) (fun t => lab_regular χ k (a t))
  rw [← card_walks_eq_wsum, wsum_step] at hc
  have hw : (#(walks χ a) : ℝ) ≤ 3 * (Fintype.card V : ℝ) ^ 5 + rainbowCount χ := by
    exact_mod_cast card_walks_le χ ha
  have h1 := (abs_le.mp hc).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have e1 : 3 / (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 6 = 3 * (Fintype.card V : ℝ) ^ 5 := by
    field_simp
  have e2 : (rainbowCount χ : ℝ) / (Fintype.card V : ℝ) ^ 6 * (Fintype.card V : ℝ) ^ 6 =
      rainbowCount χ := by
    field_simp
  have e3 : 6 / ((k : ℝ) + 1) = ((6 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) := by
    push_cast; ring
  have h3 : Tsum (αfin (lab χ) (k + 1)) (mfin χ (lab χ) (k + 1)) a * (Fintype.card V : ℝ) ^ 6 ≤
      (6 / ((k : ℝ) + 1) + 3 / (Fintype.card V : ℝ) +
        (rainbowCount χ : ℝ) / (Fintype.card V : ℝ) ^ 6) * (Fintype.card V : ℝ) ^ 6 := by
    rw [add_mul, add_mul, e1, e2, e3]
    linarith
  exact le_of_mul_le_mul_right h3 (by positivity)

end Labelling

/-! ### Passing to the limit -/

/-- (e′): the sum `T` is continuous along sequences of statistics satisfying
`0 ≤ m ≤ α(I)α(J)`; the terms in which some limit weight is `0` tend to `0` because they are at
most `Π_t α_n(I_t)`. -/
theorem tendsto_Tsum {L : Type*} [Fintype L] {αs : ℕ → L → ℝ} {ms : ℕ → Fin 6 → L → L → ℝ}
    {α : L → ℝ} {m : Fin 6 → L → L → ℝ}
    (hα : ∀ I, Tendsto (fun j => αs j I) atTop (𝓝 (α I)))
    (hm : ∀ c I J, Tendsto (fun j => ms j c I J) atTop (𝓝 (m c I J)))
    (hα0 : ∀ j I, 0 ≤ αs j I) (hm0 : ∀ j c I J, 0 ≤ ms j c I J)
    (hm1 : ∀ j c I J, ms j c I J ≤ αs j I * αs j J) (a : Fin 6 → Fin 6) :
    Tendsto (fun j => Tsum (αs j) (ms j) a) atTop (𝓝 (Tsum α m a)) := by
  unfold Tsum
  refine tendsto_finsetSum _ fun J _ => ?_
  by_cases hJ : ∀ t, α (J t) ≠ 0
  · refine Tendsto.mul (tendsto_finsetProd _ fun t _ => hα (J t))
      (tendsto_finsetProd _ fun t _ => ?_)
    exact (hm _ _ _).div ((hα _).mul (hα _)) (mul_ne_zero (hJ t) (hJ (t + 1)))
  · have hz : ∏ t, α (J t) = 0 := by
      obtain ⟨t0, ht0⟩ := not_forall.mp hJ
      exact Finset.prod_eq_zero (Finset.mem_univ t0) (not_not.mp ht0)
    rw [hz, zero_mul]
    have hlim : Tendsto (fun j => ∏ t, αs j (J t)) atTop (𝓝 0) := by
      have := tendsto_finsetProd (univ : Finset (Fin 6)) (fun t _ => hα (J t))
      rwa [hz] at this
    refine squeeze_zero (fun j => ?_) (fun j => ?_) hlim
    · exact mul_nonneg (Finset.prod_nonneg fun t _ => hα0 j _)
        (Finset.prod_nonneg fun t _ => div_nonneg (hm0 j _ _ _) (mul_nonneg (hα0 j _) (hα0 j _)))
    · calc (∏ t, αs j (J t)) * ∏ t, ms j (a t) (J t) (J (t + 1)) / (αs j (J t) * αs j (J (t + 1)))
          ≤ (∏ t, αs j (J t)) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun t _ => hα0 j _)
            exact Finset.prod_le_one₀
              (fun t _ => div_nonneg (hm0 j _ _ _) (mul_nonneg (hα0 j _) (hα0 j _)))
              (fun t _ => div_le_one_of_le₀ (hm1 j _ _ _) (mul_nonneg (hα0 j _) (hα0 j _)))
        _ = ∏ t, αs j (J t) := mul_one _

/-- The diagonal argument of C.2, by Tychonoff: countably many sequences in `[0,1]` have a common
convergent subsequence. -/
theorem exists_subseq_tendsto {ι : Type*} [Countable ι] (u : ℕ → ι → ℝ)
    (hu : ∀ n i, u n i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (φ : ℕ → ℕ) (l : ι → ℝ), StrictMono φ ∧
      ∀ i, Tendsto (fun j => u (φ j) i) atTop (𝓝 (l i)) := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨l, -, φ, hφ, hl⟩ := hc.tendsto_subseq (x := u) (fun n i _ => hu n i)
  exact ⟨φ, l, hφ, fun i => (tendsto_pi_nhds.mp hl) i⟩

/-- TOP_v2 C.2 ("Subsequence", (c′), (d′), (e′)) and C.4 (B3)(1)–(3).  Under the hypotheses of
Theorem LIM there are a subsequence `φ` and limit statistics `S` such that the statistics
`m_{φ(j),c}(I,J)` of the labellings `lab (χ (φ j))` converge to `S.m`, and
`T_{a,k+1} ≤ 6/(k+1)` for every injective `a`. -/
theorem finite_side (N : ℕ → ℕ) (χ : ∀ n, Colouring (Fin (N n)))
    (hbal : ∀ n, ∃ d, Balanced d (χ n)) (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun n => (rainbowCount (χ n) : ℝ) / (N n : ℝ) ^ 6) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (S : LimSys bseq), StrictMono φ ∧
      (∀ k c I J, Tendsto (fun j => mfin (χ (φ j)) (lab (χ (φ j))) k c I J) atTop
        (𝓝 (S.m k c I J))) ∧
      (∀ (k : ℕ) (a : Fin 6 → Fin 6), Function.Injective a → S.T (k + 1) a ≤ 6 / ((k : ℝ) + 1)) := by
  -- all statistics as one sequence in a countable product of intervals
  let ι : Type := (Σ k, Lab bseq k) ⊕ (Σ k, Fin 6 × Lab bseq k × Lab bseq k)
  let u : ℕ → ι → ℝ := fun n => Sum.elim (fun p => αfin (lab (χ n)) p.1 p.2)
    (fun p => mfin (χ n) (lab (χ n)) p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hu : ∀ n i, u n i ∈ Set.Icc (0 : ℝ) 1 := by
    rintro n (p | p)
    · exact ⟨αfin_nonneg _ _ _, αfin_le_one _ _ _⟩
    · exact ⟨mfin_nonneg _ _ _ _ _ _, mfin_le_one _ _ _ _ _ _⟩
  obtain ⟨φ, lm, hφ, hl⟩ := exists_subseq_tendsto u hu
  have hα : ∀ k I, Tendsto (fun j => αfin (lab (χ (φ j))) k I) atTop
      (𝓝 (lm (Sum.inl ⟨k, I⟩))) := fun k I => hl (Sum.inl ⟨k, I⟩)
  have hm : ∀ k c I J, Tendsto (fun j => mfin (χ (φ j)) (lab (χ (φ j))) k c I J) atTop
      (𝓝 (lm (Sum.inr ⟨k, c, I, J⟩))) := fun k c I J => hl (Sum.inr ⟨k, c, I, J⟩)
  have hNφ : Tendsto (fun j => N (φ j)) atTop atTop := hN.comp hφ.tendsto_atTop
  have hpos : ∀ᶠ j in atTop, 0 < N (φ j) := hNφ.eventually_gt_atTop 0
  have hinv : Tendsto (fun j => 1 / (N (φ j) : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hNφ)
  refine ⟨φ,
    { α := fun k I => lm (Sum.inl ⟨k, I⟩)
      m := fun k c I J => lm (Sum.inr ⟨k, c, I, J⟩)
      α_nonneg := fun k I => ge_of_tendsto' (hα k I) (fun j => αfin_nonneg _ _ _)
      α_zero := fun I => by
        refine tendsto_nhds_unique (hα 0 I) (tendsto_const_nhds.congr' ?_)
        filter_upwards [hpos] with j hj
        have : Nonempty (Fin (N (φ j))) := ⟨⟨0, hj⟩⟩
        exact (αfin_zero _ I).symm
      α_proj := fun k l h I => by
        refine tendsto_nhds_unique (hα k I) ?_
        have : Tendsto (fun j => ∑ I' : Lab bseq l,
            if proj h I' = I then αfin (lab (χ (φ j))) l I' else 0) atTop
            (𝓝 (∑ I' : Lab bseq l, if proj h I' = I then lm (Sum.inl ⟨l, I'⟩) else 0)) := by
          refine tendsto_finsetSum _ fun I' _ => ?_
          split_ifs
          · exact hα l I'
          · exact tendsto_const_nhds
        exact this.congr (fun j => (αfin_proj _ h I).symm)
      m_nonneg := fun k c I J => ge_of_tendsto' (hm k c I J) (fun j => mfin_nonneg _ _ _ _ _ _)
      m_symm := fun k c I J =>
        tendsto_nhds_unique (hm k c I J) ((hm k c J I).congr (fun j => mfin_symm _ _ _ _ _ _))
      m_proj := fun k l h c I J => by
        refine tendsto_nhds_unique (hm k c I J) ?_
        have : Tendsto (fun j => ∑ I' : Lab bseq l, ∑ J' : Lab bseq l,
            if proj h I' = I ∧ proj h J' = J then mfin (χ (φ j)) (lab (χ (φ j))) l c I' J' else 0)
            atTop (𝓝 (∑ I' : Lab bseq l, ∑ J' : Lab bseq l,
              if proj h I' = I ∧ proj h J' = J then lm (Sum.inr ⟨l, c, I', J'⟩) else 0)) := by
          refine tendsto_finsetSum _ fun I' _ => tendsto_finsetSum _ fun J' _ => ?_
          split_ifs
          · exact hm l c I' J'
          · exact tendsto_const_nhds
        exact this.congr (fun j => (mfin_proj _ _ h c I J).symm)
      m_sum := fun k I J => by
        have h1 : Tendsto (fun j => ∑ c, mfin (χ (φ j)) (lab (χ (φ j))) k c I J) atTop
            (𝓝 (∑ c, lm (Sum.inr ⟨k, c, I, J⟩))) :=
          tendsto_finsetSum _ fun c _ => hm k c I J
        have h2 : Tendsto (fun j => αfin (lab (χ (φ j))) k I * αfin (lab (χ (φ j))) k J) atTop
            (𝓝 (lm (Sum.inl ⟨k, I⟩) * lm (Sum.inl ⟨k, J⟩))) := (hα k I).mul (hα k J)
        have h3 : Tendsto (fun j => αfin (lab (χ (φ j))) k I * αfin (lab (χ (φ j))) k J -
            1 / (N (φ j) : ℝ)) atTop (𝓝 (lm (Sum.inl ⟨k, I⟩) * lm (Sum.inl ⟨k, J⟩))) := by
          simpa using h2.sub hinv
        refine le_antisymm (le_of_tendsto_of_tendsto' h1 h2 (fun j => sum_mfin_le _ _ _ _ _))
          (le_of_tendsto_of_tendsto' h3 h1 (fun j => ?_))
        have := sum_mfin_ge (χ (φ j)) (lab (χ (φ j))) k I J
        rwa [Fintype.card_fin] at this
      m_deg := fun k c I => by
        have h1 : Tendsto (fun j => ∑ J, mfin (χ (φ j)) (lab (χ (φ j))) k c I J) atTop
            (𝓝 (∑ J, lm (Sum.inr ⟨k, c, I, J⟩))) :=
          tendsto_finsetSum _ fun J _ => hm k c I J
        have h2 : Tendsto (fun j => αfin (lab (χ (φ j))) k I *
            (1 / 6 - 1 / 6 * (1 / (N (φ j) : ℝ)))) atTop (𝓝 (lm (Sum.inl ⟨k, I⟩) / 6)) := by
          have := (hα k I).mul ((tendsto_const_nhds (x := (1 / 6 : ℝ))).sub (hinv.const_mul (1 / 6)))
          simp only [mul_zero, sub_zero] at this
          have e : lm (Sum.inl ⟨k, I⟩) / 6 = lm (Sum.inl ⟨k, I⟩) * (1 / 6) := by ring
          rw [e]
          exact this
        refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
        filter_upwards [hpos] with j hj
        have : Nonempty (Fin (N (φ j))) := ⟨⟨0, hj⟩⟩
        obtain ⟨d, hd⟩ := hbal (φ j)
        have hcard := hd.card_eq
        rw [Fintype.card_fin] at hcard
        have hNj : (N (φ j) : ℝ) = 6 * d + 1 := by exact_mod_cast hcard
        have hNpos : (0 : ℝ) < N (φ j) := by exact_mod_cast hj
        change ∑ J, mfin (χ (φ j)) (lab (χ (φ j))) k c I J = _
        rw [sum_mfin_right hd, Fintype.card_fin]
        congr 1
        rw [hNj] at hNpos ⊢
        field_simp
        ring },
    hφ, hm, ?_⟩
  -- (B3)(1)–(3): `T_{a,k+1} ≤ 6/(k+1)`
  intro k a ha
  have hT := tendsto_Tsum (hα (k + 1)) (fun c I J => hm (k + 1) c I J)
    (fun j I => αfin_nonneg _ _ _) (fun j c I J => mfin_nonneg _ _ _ _ _ _)
    (fun j c I J => mfin_le _ _ _ _ _ _) a
  have hb : Tendsto (fun j => 6 / ((k : ℝ) + 1) + 3 / (N (φ j) : ℝ) +
      (rainbowCount (χ (φ j)) : ℝ) / (N (φ j) : ℝ) ^ 6) atTop (𝓝 (6 / ((k : ℝ) + 1))) := by
    have h3 : Tendsto (fun j => 3 / (N (φ j) : ℝ)) atTop (𝓝 0) := by
      have := hinv.const_mul 3
      simp only [mul_zero, mul_one_div] at this
      exact this
    have := (tendsto_const_nhds (x := 6 / ((k : ℝ) + 1))).add h3 |>.add
      (hr.comp hφ.tendsto_atTop)
    simpa using this
  refine le_of_tendsto_of_tendsto hT hb ?_
  filter_upwards [hpos] with j hj
  have : Nonempty (Fin (N (φ j))) := ⟨⟨0, hj⟩⟩
  have := Tsum_fin_le (χ (φ j)) ha k
  rwa [Fintype.card_fin] at this

end Erdos811.Lim
