/-
TOP_v2 Part C, section C.1: finite stepping and weak regularity for six matrices.

* `step F ℓ` : the stepping of a matrix `F : V → V → ℝ` by a labelling `ℓ : V → L`;
* (S1) `sum_step_mul`, (S2) `energy_refine`, (S3) `energy_le`;
* `CutLE F ε` : "the cut norm of `F` is at most `ε`", i.e. `|Σ_{i∈S, j∈T} F i j| ≤ ε N²` for all `S, T`;
* Lemma C.1 `weak_regularity`.

Everything here is finite; no measure theory.  Sums are not normalized.
-/
import Erdos811.Top.Defs

open Finset

namespace Erdos811.Lim

noncomputable section

section Step

variable {V : Type*} [Fintype V] {L : Type*} [DecidableEq L]

/-- `Σ_{i ∈ ℓ⁻¹(I), j ∈ ℓ⁻¹(J)} F i j`. -/
def blockSum (F : V → V → ℝ) (ℓ : V → L) (I J : L) : ℝ :=
  ∑ i, ∑ j, if ℓ i = I ∧ ℓ j = J then F i j else 0

/-- `|ℓ⁻¹(I)|`. -/
def cnt (ℓ : V → L) (I : L) : ℕ := #(univ.filter fun i => ℓ i = I)

/-- TOP_v2 C.1: the **stepping** `F_ℓ` of `F` by the labelling `ℓ`:
`F_ℓ(i,j) := (Σ_{i′∈ℓ⁻¹(ℓ(i)), j′∈ℓ⁻¹(ℓ(j))} F(i′,j′)) / (|ℓ⁻¹(ℓ(i))| · |ℓ⁻¹(ℓ(j))|)`. -/
def step (F : V → V → ℝ) (ℓ : V → L) (i j : V) : ℝ :=
  blockSum F ℓ (ℓ i) (ℓ j) / ((cnt ℓ (ℓ i) : ℝ) * (cnt ℓ (ℓ j) : ℝ))

/-- The stepping depends only on the partition induced by the labelling. -/
theorem step_congr {L' : Type*} [DecidableEq L'] (F : V → V → ℝ) {ℓ : V → L} {ℓ' : V → L'}
    (h : ∀ v w, ℓ v = ℓ w ↔ ℓ' v = ℓ' w) : step F ℓ = step F ℓ' := by
  funext i j
  simp only [step, blockSum, cnt, h]

theorem cnt_pos (ℓ : V → L) (i : V) : 0 < cnt ℓ (ℓ i) :=
  Finset.card_pos.mpr ⟨i, by simp⟩

theorem sum_ind (ℓ : V → L) (I : L) (φ : V → ℝ) (hφ : ∀ i, ℓ i = I → φ i = 1) :
    ∑ i, (if ℓ i = I then φ i else 0) = cnt ℓ I := by
  rw [cnt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ℓ i = I <;> simp [h, hφ]

theorem sum_ind2 (ℓ : V → L) (I J : L) :
    ∑ i, ∑ j, (if ℓ i = I ∧ ℓ j = J then (1 : ℝ) else 0) = (cnt ℓ I : ℝ) * cnt ℓ J := by
  rw [← sum_ind ℓ I (fun _ => 1) (fun _ _ => rfl), ← sum_ind ℓ J (fun _ => 1) (fun _ _ => rfl),
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : ℓ i = I <;> by_cases h2 : ℓ j = J <;> simp [h1, h2]

theorem blockSum_eq_zero (F : V → V → ℝ) (ℓ : V → L) (I J : L)
    (h : (cnt ℓ I : ℝ) * cnt ℓ J = 0) : blockSum F ℓ I J = 0 := by
  have h' : cnt ℓ I = 0 ∨ cnt ℓ J = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  unfold blockSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  exfalso
  rcases h' with h' | h'
  · rw [cnt, Finset.card_eq_zero] at h'
    exact Finset.notMem_empty i (h' ▸ by simp [h1])
  · rw [cnt, Finset.card_eq_zero] at h'
    exact Finset.notMem_empty j (h' ▸ by simp [h2])

/-- Group a double sum by the labels of the two indices. -/
theorem sum_fiber2 [Fintype L] (ℓ : V → L) (Φ : V → V → ℝ) :
    ∑ i, ∑ j, Φ i j = ∑ I, ∑ J, ∑ i, ∑ j, if ℓ i = I ∧ ℓ j = J then Φ i j else 0 := by
  symm
  calc ∑ I, ∑ J, ∑ i, ∑ j, (if ℓ i = I ∧ ℓ j = J then Φ i j else 0)
      = ∑ I, ∑ i, ∑ J, ∑ j, (if ℓ i = I ∧ ℓ j = J then Φ i j else 0) :=
        Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ i, ∑ I, ∑ J, ∑ j, (if ℓ i = I ∧ ℓ j = J then Φ i j else 0) := Finset.sum_comm
    _ = ∑ i, ∑ I, ∑ j, ∑ J, (if ℓ i = I ∧ ℓ j = J then Φ i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ I, ∑ J, (if ℓ i = I ∧ ℓ j = J then Φ i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, Φ i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (ℓ i), Finset.sum_eq_single (ℓ j)]
        · simp
        · intro J _ hJ
          simp [Ne.symm hJ]
        · simp
        · intro I _ hI
          simp [Ne.symm hI]
        · simp

/-- TOP_v2 C.1 **(S1)**: `⟨F_ℓ, G⟩ = ⟨F, G⟩` for every `ℓ`-step `G` (here `G i j = g (ℓ i) (ℓ j)`). -/
theorem sum_step_mul [Fintype L] (F : V → V → ℝ) (ℓ : V → L) (g : L → L → ℝ) :
    ∑ i, ∑ j, step F ℓ i j * g (ℓ i) (ℓ j) = ∑ i, ∑ j, F i j * g (ℓ i) (ℓ j) := by
  rw [sum_fiber2 ℓ, sum_fiber2 ℓ (fun i j => F i j * g (ℓ i) (ℓ j))]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  have h1 : ∑ i, ∑ j, (if ℓ i = I ∧ ℓ j = J then step F ℓ i j * g (ℓ i) (ℓ j) else 0) =
      ∑ i, ∑ j, (if ℓ i = I ∧ ℓ j = J then (1 : ℝ) else 0) *
        (blockSum F ℓ I J / ((cnt ℓ I : ℝ) * cnt ℓ J) * g I J) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ℓ i = I ∧ ℓ j = J
    · obtain ⟨rfl, rfl⟩ := h
      simp [step]
    · simp [h]
  have h2 : ∑ i, ∑ j, (if ℓ i = I ∧ ℓ j = J then F i j * g (ℓ i) (ℓ j) else 0) =
      blockSum F ℓ I J * g I J := by
    unfold blockSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ℓ i = I ∧ ℓ j = J
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  rw [h1, h2]
  simp only [← Finset.sum_mul]
  rw [sum_ind2]
  by_cases h0 : (cnt ℓ I : ℝ) * cnt ℓ J = 0
  · rw [blockSum_eq_zero F ℓ I J h0]
    simp
  · have ha : (cnt ℓ I : ℝ) ≠ 0 := left_ne_zero_of_mul h0
    have hb : (cnt ℓ J : ℝ) ≠ 0 := right_ne_zero_of_mul h0
    field_simp

theorem sum_step_mul_step [Fintype L] (F : V → V → ℝ) (ℓ : V → L) :
    ∑ i, ∑ j, step F ℓ i j * step F ℓ i j = ∑ i, ∑ j, F i j * step F ℓ i j :=
  sum_step_mul F ℓ (fun I J => blockSum F ℓ I J / ((cnt ℓ I : ℝ) * cnt ℓ J))

/-- (S1) for a refinement: if `ℓ = π ∘ ℓ'` then `⟨F_{ℓ'}, F_ℓ⟩ = ⟨F, F_ℓ⟩`. -/
theorem sum_step_mul_step_of_refines {L' : Type*} [Fintype L'] [DecidableEq L'] (F : V → V → ℝ)
    (ℓ : V → L) (ℓ' : V → L') (π : L' → L) (hπ : ∀ v, ℓ v = π (ℓ' v)) :
    ∑ i, ∑ j, step F ℓ' i j * step F ℓ i j = ∑ i, ∑ j, F i j * step F ℓ i j := by
  have := sum_step_mul F ℓ'
    (fun I J => blockSum F ℓ (π I) (π J) / ((cnt ℓ (π I) : ℝ) * cnt ℓ (π J)))
  simp only [← hπ] at this
  exact this

/-- TOP_v2 C.1 **(S2)**: if `ℓ'` refines `ℓ` then `‖F_{ℓ'}‖² = ‖F_ℓ‖² + ‖F_{ℓ'} − F_ℓ‖²`. -/
theorem energy_refine {L' : Type*} [Fintype L] [Fintype L'] [DecidableEq L'] (F : V → V → ℝ)
    (ℓ : V → L) (ℓ' : V → L') (π : L' → L) (hπ : ∀ v, ℓ v = π (ℓ' v)) :
    ∑ i, ∑ j, step F ℓ' i j ^ 2 =
      ∑ i, ∑ j, step F ℓ i j ^ 2 + ∑ i, ∑ j, (step F ℓ' i j - step F ℓ i j) ^ 2 := by
  have h1 := sum_step_mul_step_of_refines F ℓ ℓ' π hπ
  have h2 := sum_step_mul_step F ℓ
  have key : ∀ i j, (step F ℓ' i j - step F ℓ i j) ^ 2 =
      step F ℓ' i j ^ 2 - 2 * (step F ℓ' i j * step F ℓ i j) + step F ℓ i j * step F ℓ i j := by
    intro i j; ring
  have key2 : ∀ i j, step F ℓ i j ^ 2 = step F ℓ i j * step F ℓ i j := by
    intro i j; ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [key2 ] at *
  linarith

/-- TOP_v2 C.1 **(S3)**: `‖F_ℓ‖² ≤ ‖F‖²`. -/
theorem energy_le [Fintype L] (F : V → V → ℝ) (ℓ : V → L) :
    ∑ i, ∑ j, step F ℓ i j ^ 2 ≤ ∑ i, ∑ j, F i j ^ 2 := by
  have h2 := sum_step_mul_step F ℓ
  have h0 : 0 ≤ ∑ i, ∑ j, (F i j - step F ℓ i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have key : ∀ i j, (F i j - step F ℓ i j) ^ 2 =
      F i j ^ 2 - 2 * (F i j * step F ℓ i j) + step F ℓ i j * step F ℓ i j := by
    intro i j; ring
  have key2 : ∀ i j, step F ℓ i j ^ 2 = step F ℓ i j * step F ℓ i j := by
    intro i j; ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  simp only [key2]
  linarith

/-- "The cut norm of `F` is at most `ε`": `|Σ_{i∈S, j∈T} F i j| ≤ ε N²` for all `S, T ⊆ V`.
(TOP_v2 C.1: `‖F‖_□ := N⁻² max_{S,T} |Σ_{i∈S, j∈T} F(i,j)|`.) -/
def CutLE (F : V → V → ℝ) (ε : ℝ) : Prop :=
  ∀ S T : Finset V, |∑ i ∈ S, ∑ j ∈ T, F i j| ≤ ε * (Fintype.card V : ℝ) ^ 2

end Step

section WeakRegularity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The energy `E(ℓ) = Σ_c ‖(F_c)_ℓ‖²` (not normalized). -/
def energy {L : Type*} [DecidableEq L] (F : Fin 6 → V → V → ℝ) (ℓ : V → L) : ℝ :=
  ∑ c, ∑ i, ∑ j, step (F c) ℓ i j ^ 2

omit [DecidableEq V] in
theorem energy_nonneg {L : Type*} [DecidableEq L] (F : Fin 6 → V → V → ℝ) (ℓ : V → L) :
    0 ≤ energy F ℓ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
theorem energy_le_six {L : Type*} [Fintype L] [DecidableEq L] (F : Fin 6 → V → V → ℝ)
    (hF : ∀ c i j, F c i j ∈ Set.Icc (0 : ℝ) 1) (ℓ : V → L) :
    energy F ℓ ≤ 6 * (Fintype.card V : ℝ) ^ 2 := by
  have h : ∀ c, ∑ i, ∑ j, step (F c) ℓ i j ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
    intro c
    refine (energy_le (F c) ℓ).trans ?_
    calc ∑ i, ∑ j, F c i j ^ 2 ≤ ∑ _i : V, ∑ _j : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          obtain ⟨h0, h1⟩ := hF c i j
          nlinarith
      _ = (Fintype.card V : ℝ) ^ 2 := by simp [sq]
  calc energy F ℓ ≤ ∑ _c : Fin 6, (Fintype.card V : ℝ) ^ 2 := Finset.sum_le_sum fun c _ => h c
    _ = 6 * (Fintype.card V : ℝ) ^ 2 := by simp

theorem sum_sum_eq_ite (S T : Finset V) (X : V → V → ℝ) :
    ∑ i ∈ S, ∑ j ∈ T, X i j = ∑ i, ∑ j, X i j * (if i ∈ S ∧ j ∈ T then (1 : ℝ) else 0) := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]
    · intro j _ hj
      simp [hj]
  · intro i _ hi
    simp [hi]

/-- The energy increment of Lemma C.1, for an arbitrary refinement `ℓ'` of `ℓ` for which `1_{S×T}`
is `ℓ'`-step: if `S, T` witness that `ℓ` is not `ε`-regular for `F c`, then
`E(ℓ') > E(ℓ) + ε² N²`. -/
theorem energy_increment_aux {L L' : Type*} [Fintype L] [DecidableEq L] [Fintype L']
    [DecidableEq L'] (F : Fin 6 → V → V → ℝ) (ℓ : V → L) (ℓ' : V → L') (π : L' → L)
    (hπ : ∀ v, ℓ v = π (ℓ' v)) {ε : ℝ} (hε : 0 < ε) (c : Fin 6) (S T : Finset V)
    (g : L' → L' → ℝ) (hg : ∀ i j, (if i ∈ S ∧ j ∈ T then (1 : ℝ) else 0) = g (ℓ' i) (ℓ' j))
    (h : ε * (Fintype.card V : ℝ) ^ 2 < |∑ i ∈ S, ∑ j ∈ T, (F c i j - step (F c) ℓ i j)|) :
    energy F ℓ + ε ^ 2 * (Fintype.card V : ℝ) ^ 2 < energy F ℓ' := by
  -- (S2) for every colour
  have hS2 : ∀ c', ∑ i, ∑ j, step (F c') ℓ' i j ^ 2 =
      ∑ i, ∑ j, step (F c') ℓ i j ^ 2 + ∑ i, ∑ j, (step (F c') ℓ' i j - step (F c') ℓ i j) ^ 2 :=
    fun c' => energy_refine (F c') ℓ ℓ' π hπ
  have hnn : ∀ c', 0 ≤ ∑ i, ∑ j, (step (F c') ℓ' i j - step (F c') ℓ i j) ^ 2 :=
    fun c' => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- (S1): the sums over `S × T` of `F_{ℓ'}` and of `F` agree
  have hS1 : ∑ i ∈ S, ∑ j ∈ T, step (F c) ℓ' i j = ∑ i ∈ S, ∑ j ∈ T, F c i j := by
    rw [sum_sum_eq_ite S T, sum_sum_eq_ite S T]
    simp only [hg]
    exact sum_step_mul (F c) ℓ' g
  have hD : ∑ i ∈ S, ∑ j ∈ T, (step (F c) ℓ' i j - step (F c) ℓ i j) =
      ∑ i ∈ S, ∑ j ∈ T, (F c i j - step (F c) ℓ i j) := by
    simp only [Finset.sum_sub_distrib, hS1]
  rw [← hD] at h
  -- Cauchy–Schwarz
  obtain ⟨D, hDdef⟩ : ∃ D : V → V → ℝ, D = fun i j => step (F c) ℓ' i j - step (F c) ℓ i j :=
    ⟨_, rfl⟩
  have hDc : ∑ i, ∑ j, (step (F c) ℓ' i j - step (F c) ℓ i j) ^ 2 = ∑ i, ∑ j, D i j ^ 2 := by
    rw [hDdef]
  have h' : ε * (Fintype.card V : ℝ) ^ 2 < |∑ i ∈ S, ∑ j ∈ T, D i j| := by
    rw [hDdef]; exact h
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card V : ℝ) := ⟨_, rfl⟩
  rw [← hN] at h' ⊢
  have hCS : (∑ i ∈ S, ∑ j ∈ T, D i j) ^ 2 ≤ N ^ 2 * ∑ i, ∑ j, D i j ^ 2 := by
    have h1 : (∑ p ∈ S ×ˢ T, D p.1 p.2) ^ 2 ≤ (#(S ×ˢ T) : ℝ) * ∑ p ∈ S ×ˢ T, D p.1 p.2 ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.sum_product] at h1
    have h2 : ∑ p ∈ S ×ˢ T, D p.1 p.2 ^ 2 ≤ ∑ i, ∑ j, D i j ^ 2 := by
      rw [← Finset.sum_product' univ univ (fun i j => D i j ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => sq_nonneg _)
    have h3 : (#(S ×ˢ T) : ℝ) ≤ N ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul, hN, sq]
      exact mul_le_mul (by exact_mod_cast Finset.card_le_univ S)
        (by exact_mod_cast Finset.card_le_univ T) (by positivity) (by positivity)
    have h4 : 0 ≤ ∑ p ∈ S ×ˢ T, D p.1 p.2 ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    calc (∑ i ∈ S, ∑ j ∈ T, D i j) ^ 2 ≤ (#(S ×ˢ T) : ℝ) * ∑ p ∈ S ×ˢ T, D p.1 p.2 ^ 2 := h1
      _ ≤ N ^ 2 * ∑ p ∈ S ×ˢ T, D p.1 p.2 ^ 2 := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N ^ 2 * ∑ i, ∑ j, D i j ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ i ∈ S, ∑ j ∈ T, D i j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ i, ∑ j, D i j ^ 2 := ⟨_, rfl⟩
  rw [← hX] at h' hCS
  rw [← hY] at hCS
  have hNpos : 0 < N ^ 2 := by
    by_contra hcon
    have hN0 : N ^ 2 = 0 := le_antisymm (not_lt.mp hcon) (sq_nonneg _)
    rw [hN0, zero_mul] at hCS
    have h0 : X = 0 := by nlinarith [sq_nonneg X]
    rw [h0, abs_zero, hN0, mul_zero] at h'
    exact lt_irrefl _ h'
  have hsq : (ε * N ^ 2) ^ 2 < X ^ 2 := by
    rw [← sq_abs X]
    exact pow_lt_pow_left₀ h' (by positivity) (by norm_num)
  have hinc : ε ^ 2 * N ^ 2 < Y := by
    have h5 : N ^ 2 * (ε ^ 2 * N ^ 2) < N ^ 2 * Y := by
      calc N ^ 2 * (ε ^ 2 * N ^ 2) = (ε * N ^ 2) ^ 2 := by ring
        _ < X ^ 2 := hsq
        _ ≤ N ^ 2 * Y := hCS
    exact lt_of_mul_lt_mul_left h5 hNpos.le
  -- sum over the colours
  have hsum : energy F ℓ' - energy F ℓ =
      ∑ c', ∑ i, ∑ j, (step (F c') ℓ' i j - step (F c') ℓ i j) ^ 2 := by
    unfold energy
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c' _ => by rw [hS2 c']; ring
  have hge : ∑ i, ∑ j, (step (F c) ℓ' i j - step (F c) ℓ i j) ^ 2 ≤
      ∑ c', ∑ i, ∑ j, (step (F c') ℓ' i j - step (F c') ℓ i j) ^ 2 :=
    Finset.single_le_sum (f := fun c' => ∑ i, ∑ j, (step (F c') ℓ' i j - step (F c') ℓ i j) ^ 2)
      (fun c' _ => hnn c') (Finset.mem_univ c)
  rw [hDc, ← hY] at hge
  linarith

/-- The energy increment of Lemma C.1: if `S, T` witness that `ℓ` is not `ε`-regular for `F c`, then
adding the two bits `(v ∈ S, v ∈ T)` to the label raises the energy by more than `ε² N²`. -/
theorem energy_increment {L : Type*} [Fintype L] [DecidableEq L] (F : Fin 6 → V → V → ℝ)
    (ℓ : V → L) {ε : ℝ} (hε : 0 < ε) (c : Fin 6) (S T : Finset V)
    (h : ε * (Fintype.card V : ℝ) ^ 2 < |∑ i ∈ S, ∑ j ∈ T, (F c i j - step (F c) ℓ i j)|) :
    energy F ℓ + ε ^ 2 * (Fintype.card V : ℝ) ^ 2 <
      energy F (fun v => (ℓ v, (decide (v ∈ S), decide (v ∈ T)))) :=
  energy_increment_aux F ℓ (fun v => (ℓ v, (decide (v ∈ S), decide (v ∈ T)))) Prod.fst
    (fun _ => rfl) hε c S T
    (fun I J => if I.2.1 = true ∧ J.2.2 = true then (1 : ℝ) else 0)
    (fun i j => by simp) h

/-- Lemma C.1 in inductive form: `j` further refinement steps suffice once the energy is within
`j ε² N²` of its maximum `6 N²`. -/
theorem weak_regularity_aux (F : Fin 6 → V → V → ℝ) (hF : ∀ c i j, F c i j ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ (s : ℕ) (L0 : Type) [Fintype L0] [DecidableEq L0] (ℓ0 : V → L0),
      6 * (Fintype.card V : ℝ) ^ 2 ≤ energy F ℓ0 + s * (ε ^ 2 * (Fintype.card V : ℝ) ^ 2) →
      ∃ κ : V → (Fin s → Bool × Bool),
        ∀ c, CutLE (fun i j => F c i j - step (F c) (fun v => (ℓ0 v, κ v)) i j) ε := by
  intro s
  induction s with
  | zero =>
    intro L0 _ _ ℓ0 hE
    by_cases hreg : ∀ c, CutLE (fun i j => F c i j - step (F c) ℓ0 i j) ε
    · refine ⟨fun _ => Fin.elim0, fun c => ?_⟩
      rw [← step_congr (F c) (ℓ := ℓ0) (ℓ' := fun v => (ℓ0 v, (Fin.elim0 : Fin 0 → Bool × Bool)))
        (fun v w => by simp)]
      exact hreg c
    · exfalso
      simp only [CutLE, not_forall, not_le] at hreg
      obtain ⟨c, S, T, h⟩ := hreg
      have h1 := energy_increment F ℓ0 hε c S T h
      have h2 := energy_le_six F hF (fun v => (ℓ0 v, (decide (v ∈ S), decide (v ∈ T))))
      have h3 : 0 < ε ^ 2 * (Fintype.card V : ℝ) ^ 2 → False := by
        intro h3
        simp only [Nat.cast_zero, zero_mul, add_zero] at hE
        linarith
      have h4 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
        by_contra hcon
        have hN0 : (Fintype.card V : ℝ) ^ 2 = 0 := le_antisymm (not_lt.mp hcon) (sq_nonneg _)
        simp only [Nat.cast_zero, zero_mul, add_zero] at hE
        rw [hN0] at h1 h2 hE
        linarith
      exact h3 (by positivity)
  | succ s ih =>
    intro L0 _ _ ℓ0 hE
    by_cases hreg : ∀ c, CutLE (fun i j => F c i j - step (F c) ℓ0 i j) ε
    · refine ⟨fun _ _ => (false, false), fun c => ?_⟩
      rw [← step_congr (F c) (ℓ := ℓ0)
        (ℓ' := fun v => (ℓ0 v, (fun _ => (false, false) : Fin (s + 1) → Bool × Bool)))
        (fun v w => by simp)]
      exact hreg c
    · simp only [CutLE, not_forall, not_le] at hreg
      obtain ⟨c, S, T, h⟩ := hreg
      have h1 := energy_increment F ℓ0 hε c S T h
      obtain ⟨κ', hκ'⟩ := ih (L0 × (Bool × Bool))
        (fun v => (ℓ0 v, (decide (v ∈ S), decide (v ∈ T)))) (by
          push_cast at hE
          linarith)
      refine ⟨fun v => Fin.cons (decide (v ∈ S), decide (v ∈ T)) (κ' v), fun c' => ?_⟩
      rw [step_congr (F c')
        (ℓ := fun v => (ℓ0 v, (Fin.cons (decide (v ∈ S), decide (v ∈ T)) (κ' v) :
          Fin (s + 1) → Bool × Bool)))
        (ℓ' := fun v => ((ℓ0 v, (decide (v ∈ S), decide (v ∈ T))), κ' v))
        (fun v w => by
          simp only [Prod.mk.injEq, Fin.cons_inj]
          tauto)]
      exact hκ' c'

/-- TOP_v2 **Lemma C.1** (weak regularity for six matrices, refining a given labelling).  Let
`ε > 0` and `6 ≤ s ε²`.  For all `F_0,…,F_5 : V×V → [0,1]` and every labelling `ℓ0 : V → L0` there is
a labelling `v ↦ (ℓ0 v, κ v)`, `κ : V → (Fin s → Bool × Bool)`, with
`max_c ‖F_c − (F_c)_ℓ‖_□ ≤ ε`.  (`s` does not depend on `V`.  The source has `s = ⌊6/ε²⌋` and the
label set `𝕀_0 × [4]^s`; here `[4]^s` is `Fin s → Bool × Bool` and `s` is any number with
`6 ≤ s ε²`; for `ε = 1/k` both give `s = 6k²`.) -/
theorem weak_regularity (F : Fin 6 → V → V → ℝ) (hF : ∀ c i j, F c i j ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs : 6 ≤ s * ε ^ 2) (L0 : Type) [Fintype L0] [DecidableEq L0]
    (ℓ0 : V → L0) :
    ∃ κ : V → (Fin s → Bool × Bool),
      ∀ c, CutLE (fun i j => F c i j - step (F c) (fun v => (ℓ0 v, κ v)) i j) ε := by
  refine weak_regularity_aux F hF hε s L0 ℓ0 ?_
  have h0 := energy_nonneg F ℓ0
  have h1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  nlinarith

end WeakRegularity

end

end Erdos811.Lim
