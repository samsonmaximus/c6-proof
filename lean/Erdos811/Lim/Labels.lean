/-
TOP_v2 Part C, section C.2: labels, the statistics `α_n(I)`, `m_{n,c}(I,J)` of a nested family of
labellings, and the identities (a)–(f).  Finite; no measure theory.

A nested family of labellings of a vertex set `V` is one map `κ : V → Dig b` into digit sequences;
the labelling of level `k` is `v ↦ trunc k (κ v) : Lab b k` (the first `k` digits).  The source's
index sets `𝕀_k = [b_1]×…×[b_k]` are the types `Lab b k`; that `ℓ_{n,k}` is `ℓ_{n,l}` followed by the
projection `𝕀_l → 𝕀_k` (`k ≤ l`) holds by definition.

The structure `LimSys b` collects what the analytic part (C.3–C.5) uses of the limit statistics:
the identities (a), (b), (c′), (d′).
-/
import Erdos811.Lim.Counting

open Finset

namespace Erdos811.Lim

/-! ### Labels -/

/-- The labels of level `k`: `𝕀_k = [b_0]×…×[b_{k-1}]`. -/
abbrev Lab (b : ℕ → ℕ) (k : ℕ) : Type := (i : Fin k) → Fin (b i)

/-- Infinite digit sequences. -/
abbrev Dig (b : ℕ → ℕ) : Type := (i : ℕ) → Fin (b i)

/-- The first `k` digits. -/
def trunc {b : ℕ → ℕ} (k : ℕ) (x : Dig b) : Lab b k := fun i => x i

/-- The projection `𝕀_l → 𝕀_k` for `k ≤ l`. -/
def proj {b : ℕ → ℕ} {k l : ℕ} (h : k ≤ l) (I : Lab b l) : Lab b k :=
  fun i => I ⟨i, lt_of_lt_of_le i.2 h⟩

theorem proj_trunc {b : ℕ → ℕ} {k l : ℕ} (h : k ≤ l) (x : Dig b) :
    proj h (trunc l x) = trunc k x := rfl

theorem proj_self {b : ℕ → ℕ} {k : ℕ} (I : Lab b k) : proj (le_refl k) I = I := rfl

/-- Two sequences agree on the first `k+1` digits iff they agree on the first `k` digits and on
digit `k`. -/
theorem trunc_succ_eq_iff {b : ℕ → ℕ} (k : ℕ) (x y : Dig b) :
    trunc (k + 1) x = trunc (k + 1) y ↔ trunc k x = trunc k y ∧ x k = y k := by
  constructor
  · intro h
    refine ⟨?_, congrFun h (Fin.last k)⟩
    funext i
    exact congrFun h ⟨i, Nat.lt_succ_of_lt i.2⟩
  · rintro ⟨h1, h2⟩
    funext ⟨i, hi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact congrFun h1 ⟨i, h⟩
    · subst h
      exact h2

/-- The limit statistics of TOP_v2 C.2 with the identities (a), (b), (c′), (d′).

`α k I` is `α(I)` and `m k c I J` is `m_c(I,J)` for `I, J ∈ 𝕀_k`. -/
structure LimSys (b : ℕ → ℕ) where
  α : ∀ k, Lab b k → ℝ
  m : ∀ k, Fin 6 → Lab b k → Lab b k → ℝ
  α_nonneg : ∀ k I, 0 ≤ α k I
  /-- (a), level 0: the total mass is 1 -/
  α_zero : ∀ I, α 0 I = 1
  /-- (a): `α(I) = Σ_{I′ above I} α(I′)` -/
  α_proj : ∀ k l (h : k ≤ l) (I : Lab b k),
    α k I = ∑ I' : Lab b l, if proj h I' = I then α l I' else 0
  m_nonneg : ∀ k c I J, 0 ≤ m k c I J
  /-- (b) -/
  m_symm : ∀ k c I J, m k c I J = m k c J I
  /-- (b): `m_c(I,J) = Σ m_c(I′,J′)` over the pairs above `(I,J)` -/
  m_proj : ∀ k l (h : k ≤ l) c (I J : Lab b k),
    m k c I J = ∑ I' : Lab b l, ∑ J' : Lab b l,
      if proj h I' = I ∧ proj h J' = J then m l c I' J' else 0
  /-- (c′) -/
  m_sum : ∀ k I J, ∑ c, m k c I J = α k I * α k J
  /-- (d′) -/
  m_deg : ∀ k c I, ∑ J, m k c I J = α k I / 6

/-- `T_{a,k}` of (e), (e′) for arbitrary weights and matrices, with the convention `x / 0 = 0` (so
the sum runs over all tuples; the terms with some weight `0` vanish):
`Σ_{(J_0,…,J_5)} Π_t α(J_t) · Π_t m_{a_t}(J_t,J_{t+1}) / (α(J_t) α(J_{t+1}))`. -/
noncomputable def Tsum {L : Type*} [Fintype L] (α : L → ℝ) (m : Fin 6 → L → L → ℝ)
    (a : Fin 6 → Fin 6) : ℝ :=
  ∑ J : Fin 6 → L, (∏ t, α (J t)) * ∏ t, m (a t) (J t) (J (t + 1)) / (α (J t) * α (J (t + 1)))

/-- `T_{a,k}` of (e′). -/
noncomputable def LimSys.T {b : ℕ → ℕ} (S : LimSys b) (k : ℕ) (a : Fin 6 → Fin 6) : ℝ :=
  Tsum (S.α k) (S.m k) a

/-! ### Generic counting identities for a labelling -/

section Generic

variable {V : Type*} [Fintype V] {L : Type*} [Fintype L] [DecidableEq L]

theorem sum_fiber1 (ℓ : V → L) (φ : V → ℝ) :
    ∑ i, φ i = ∑ I, ∑ i, if ℓ i = I then φ i else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

omit [Fintype L] in
theorem cnt_eq_sum (ℓ : V → L) (I : L) : (cnt ℓ I : ℝ) = ∑ i, if ℓ i = I then (1 : ℝ) else 0 :=
  (sum_ind ℓ I (fun _ => 1) (fun _ _ => rfl)).symm

theorem sum_cnt (ℓ : V → L) : ∑ I, (cnt ℓ I : ℝ) = Fintype.card V := by
  simp only [cnt_eq_sum]
  rw [← sum_fiber1 ℓ (fun _ => 1)]
  simp

omit [Fintype L] in
theorem cnt_le (ℓ : V → L) (I : L) : (cnt ℓ I : ℝ) ≤ Fintype.card V := by
  exact_mod_cast Finset.card_le_univ _

omit [Fintype L] in
/-- (a), finite: the size of a class of a coarser labelling. -/
theorem cnt_comp {L' : Type*} [Fintype L'] [DecidableEq L'] (ℓ : V → L') (π : L' → L) (I : L) :
    (cnt (fun v => π (ℓ v)) I : ℝ) = ∑ I', if π I' = I then (cnt ℓ I' : ℝ) else 0 := by
  rw [cnt_eq_sum, sum_fiber1 ℓ]
  refine Finset.sum_congr rfl fun I' _ => ?_
  split_ifs with h
  · rw [cnt_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h' : ℓ i = I' <;> simp [h', h]
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h' : ℓ i = I' <;> simp [h', h]

omit [Fintype L] in
/-- (b), finite: block sums of a coarser labelling. -/
theorem blockSum_comp {L' : Type*} [Fintype L'] [DecidableEq L'] (F : V → V → ℝ) (ℓ : V → L')
    (π : L' → L) (I J : L) :
    blockSum F (fun v => π (ℓ v)) I J =
      ∑ I', ∑ J', if π I' = I ∧ π J' = J then blockSum F ℓ I' J' else 0 := by
  unfold blockSum
  rw [sum_fiber2 ℓ (fun i j => if π (ℓ i) = I ∧ π (ℓ j) = J then F i j else 0)]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h' : ℓ i = I' ∧ ℓ j = J'
    · obtain ⟨rfl, rfl⟩ := h'
      simp [h]
    · simp [h']
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h' : ℓ i = I' ∧ ℓ j = J'
    · obtain ⟨rfl, rfl⟩ := h'
      simp [h]
    · simp [h']

omit [Fintype L] in
theorem blockSum_nonneg {F : V → V → ℝ} (hF : ∀ i j, 0 ≤ F i j) (ℓ : V → L) (I J : L) :
    0 ≤ blockSum F ℓ I J :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact hF i j
    · exact le_rfl

omit [Fintype L] in
theorem blockSum_le {F : V → V → ℝ} (hF : ∀ i j, F i j ≤ 1) (ℓ : V → L) (I J : L) :
    blockSum F ℓ I J ≤ (cnt ℓ I : ℝ) * cnt ℓ J := by
  rw [← sum_ind2]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact hF i j
  · exact le_rfl

omit [Fintype L] in
theorem blockSum_symm {F : V → V → ℝ} (hF : ∀ i j, F i j = F j i) (ℓ : V → L) (I J : L) :
    blockSum F ℓ I J = blockSum F ℓ J I := by
  unfold blockSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hF i j]
  simp only [and_comm]

omit [Fintype L] in
theorem blockSum_sum {ι : Type*} (s : Finset ι) (F : ι → V → V → ℝ) (ℓ : V → L) (I J : L) :
    ∑ c ∈ s, blockSum (F c) ℓ I J = blockSum (fun i j => ∑ c ∈ s, F c i j) ℓ I J := by
  unfold blockSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Sum of the block sums over the second label. -/
theorem sum_blockSum_right (F : V → V → ℝ) (ℓ : V → L) (I : L) :
    ∑ J, blockSum F ℓ I J = ∑ i, if ℓ i = I then ∑ j, F i j else 0 := by
  unfold blockSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [h]
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [h]

/-- (e), generic: a sum over `V⁶` of a function of the labels, grouped by the label tuples. -/
theorem sum_walk_fiber (ℓ : V → L) (w : Fin 6 → L → L → ℝ) :
    ∑ i : Fin 6 → V, ∏ t, w t (ℓ (i t)) (ℓ (i (t + 1))) =
      ∑ J : Fin 6 → L, (∏ t, (cnt ℓ (J t) : ℝ)) * ∏ t, w t (J t) (J (t + 1)) := by
  classical
  have h1 := Finset.sum_fiberwise' (univ : Finset (Fin 6 → V)) (fun i (t : Fin 6) => ℓ (i t))
    (fun J : Fin 6 → L => ∏ t, w t (J t) (J (t + 1)))
  rw [← h1]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h2 : (univ.filter fun i : Fin 6 → V => (fun t => ℓ (i t)) = J) =
      Fintype.piFinset (fun t => univ.filter fun v => ℓ v = J t) := by
    ext i
    simp [Fintype.mem_piFinset, funext_iff]
  rw [h2, Fintype.card_piFinset]
  push_cast
  rfl

end Generic

section StepBounds

variable {V : Type*} [Fintype V] {L : Type*} [DecidableEq L]

/-- The stepping of a `[0,1]`-valued matrix is `[0,1]`-valued. -/
theorem step_mem_Icc {F : V → V → ℝ} (hF : ∀ i j, F i j ∈ Set.Icc (0 : ℝ) 1) (ℓ : V → L)
    (i j : V) : step F ℓ i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold step
  have h0 := blockSum_nonneg (fun i j => (hF i j).1) ℓ (ℓ i) (ℓ j)
  have h1 := blockSum_le (fun i j => (hF i j).2) ℓ (ℓ i) (ℓ j)
  have h2 : (0 : ℝ) ≤ (cnt ℓ (ℓ i) : ℝ) * cnt ℓ (ℓ j) := by positivity
  exact ⟨div_nonneg h0 h2, div_le_one_of_le₀ h1 h2⟩

end StepBounds

/-! ### The matrices `A_c` of a colouring -/

section Colouring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- TOP_v2 C.2: `A_c(i,j) := [i ≠ j and χ(ij) = c]`. -/
def adj (χ : Colouring V) (c : Fin 6) (i j : V) : ℝ :=
  if ∃ h : i ≠ j, χ.get i j h = c then 1 else 0

omit [Fintype V] in
theorem adj_mem_Icc (χ : Colouring V) (c : Fin 6) (i j : V) : adj χ c i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold adj
  split_ifs <;> simp

omit [Fintype V] in
theorem adj_symm (χ : Colouring V) (c : Fin 6) (i j : V) : adj χ c i j = adj χ c j i := by
  unfold adj
  have : (∃ h : i ≠ j, χ.get i j h = c) ↔ (∃ h : j ≠ i, χ.get j i h = c) := by
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨h.symm, by rw [SimpleGraph.EdgeLabeling.get_comm]; exact hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨h.symm, by rw [SimpleGraph.EdgeLabeling.get_comm]; exact hc⟩
  simp only [this]

omit [Fintype V] in
/-- `Σ_c A_c(i,j) = [i ≠ j]`. -/
theorem sum_adj (χ : Colouring V) (i j : V) : ∑ c, adj χ c i j = if i = j then 0 else 1 := by
  unfold adj
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- Balance: `Σ_j A_c(i,j) = d`. -/
theorem sum_adj_right {d : ℕ} {χ : Colouring V} (h : Balanced d χ) (c : Fin 6) (i : V) :
    ∑ j, adj χ c i j = d := by
  unfold adj
  rw [Finset.sum_boole]
  exact_mod_cast (balanced_iff_card d χ).mp h c i

/-- `N⁶ t_a(χ) = Σ_i Π_t A_{a_t}(i_t,i_{t+1})`. -/
theorem card_walks_eq_wsum (χ : Colouring V) (a : Fin 6 → Fin 6) :
    (#(walks χ a) : ℝ) = wsum (fun t => adj χ (a t)) := by
  unfold wsum walks adj
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_boole]
  push_cast
  congr

/-- (f), generic form: `N² cost_χ(ξ∘ℓ; A) = Σ_c Σ_{I,J} (block sum of A_c) q^A_c(ξ(I), ξ(J))`. -/
theorem cost_comp {L : Type*} [Fintype L] [DecidableEq L] (χ : Colouring V) (ℓ : V → L)
    (ξ : L → ℝ) (A : Finset (Fin 6)) :
    cost χ (fun v => ξ (ℓ v)) A = ((Fintype.card V : ℝ) ^ 2)⁻¹ *
      ∑ c, ∑ I, ∑ J, blockSum (adj χ c) ℓ I J * q A c (ξ I) (ξ J) := by
  unfold cost
  congr 1
  have h1 : ∀ c, ∑ I, ∑ J, blockSum (adj χ c) ℓ I J * q A c (ξ I) (ξ J) =
      ∑ i, ∑ j, adj χ c i j * q A c (ξ (ℓ i)) (ξ (ℓ j)) := by
    intro c
    rw [sum_fiber2 ℓ (fun i j => adj χ c i j * q A c (ξ (ℓ i)) (ξ (ℓ j)))]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    unfold blockSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ℓ i = I ∧ ℓ j = J
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  simp only [h1]
  have h2 : ∑ c, ∑ i, ∑ j, adj χ c i j * q A c (ξ (ℓ i)) (ξ (ℓ j)) =
      ∑ i, ∑ j, ∑ c, adj χ c i j * q A c (ξ (ℓ i)) (ξ (ℓ j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold adj
  by_cases h : i = j
  · simp [h]
  · simp [h]

end Colouring

/-! ### The statistics of a nested family of labellings -/

section Stats

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ → ℕ}

/-- TOP_v2 C.2: `α_n(I) := |ℓ_{n,k}⁻¹(I)| / N_n`. -/
noncomputable def αfin (κ : V → Dig b) (k : ℕ) (I : Lab b k) : ℝ :=
  (cnt (fun v => trunc k (κ v)) I : ℝ) / Fintype.card V

/-- TOP_v2 C.2: `m_{n,c}(I,J) := N_n⁻² · #{(i,j) : ℓ(i) = I, ℓ(j) = J, i ≠ j, χ_n(ij) = c}`. -/
noncomputable def mfin (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (c : Fin 6) (I J : Lab b k) : ℝ :=
  blockSum (adj χ c) (fun v => trunc k (κ v)) I J / (Fintype.card V : ℝ) ^ 2

omit [DecidableEq V] in
theorem αfin_nonneg (κ : V → Dig b) (k : ℕ) (I : Lab b k) : 0 ≤ αfin κ k I := by
  unfold αfin; positivity

omit [DecidableEq V] in
theorem αfin_le_one (κ : V → Dig b) (k : ℕ) (I : Lab b k) : αfin κ k I ≤ 1 := by
  unfold αfin
  exact div_le_one_of_le₀ (cnt_le _ _) (by positivity)

omit [DecidableEq V] in
/-- (a), level 0. -/
theorem αfin_zero [Nonempty V] (κ : V → Dig b) (I : Lab b 0) : αfin κ 0 I = 1 := by
  unfold αfin
  have h : cnt (fun v => trunc 0 (κ v)) I = Fintype.card V := by
    unfold cnt
    rw [Finset.filter_true_of_mem (fun v _ => Subsingleton.elim _ _), Finset.card_univ]
  rw [h]
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self this

omit [DecidableEq V] in
/-- (a). -/
theorem αfin_proj (κ : V → Dig b) {k l : ℕ} (h : k ≤ l) (I : Lab b k) :
    αfin κ k I = ∑ I' : Lab b l, if proj h I' = I then αfin κ l I' else 0 := by
  unfold αfin
  have := cnt_comp (fun v => trunc l (κ v)) (proj h) I
  simp only [proj_trunc] at this
  rw [this, Finset.sum_div]
  refine Finset.sum_congr rfl fun I' _ => ?_
  split_ifs <;> simp

theorem mfin_nonneg (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (c : Fin 6) (I J : Lab b k) :
    0 ≤ mfin χ κ k c I J := by
  unfold mfin
  exact div_nonneg (blockSum_nonneg (fun i j => (adj_mem_Icc χ c i j).1) _ _ _) (by positivity)

/-- (c), the upper bound `m_{n,c}(I,J) ≤ α_n(I) α_n(J)`. -/
theorem mfin_le (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (c : Fin 6) (I J : Lab b k) :
    mfin χ κ k c I J ≤ αfin κ k I * αfin κ k J := by
  unfold mfin αfin
  rw [div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (blockSum_le (fun i j => (adj_mem_Icc χ c i j).2) _ _ _)
    (by positivity)

theorem mfin_le_one (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (c : Fin 6) (I J : Lab b k) :
    mfin χ κ k c I J ≤ 1 :=
  (mfin_le χ κ k c I J).trans (by
    have := mul_le_mul (αfin_le_one κ k I) (αfin_le_one κ k J) (αfin_nonneg κ k J) zero_le_one
    simpa using this)

/-- (b), symmetry. -/
theorem mfin_symm (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (c : Fin 6) (I J : Lab b k) :
    mfin χ κ k c I J = mfin χ κ k c J I := by
  unfold mfin
  rw [blockSum_symm (adj_symm χ c)]

/-- (b). -/
theorem mfin_proj (χ : Colouring V) (κ : V → Dig b) {k l : ℕ} (h : k ≤ l) (c : Fin 6)
    (I J : Lab b k) :
    mfin χ κ k c I J = ∑ I' : Lab b l, ∑ J' : Lab b l,
      if proj h I' = I ∧ proj h J' = J then mfin χ κ l c I' J' else 0 := by
  unfold mfin
  have := blockSum_comp (adj χ c) (fun v => trunc l (κ v)) (proj h) I J
  simp only [proj_trunc] at this
  rw [this, Finset.sum_div]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun J' _ => ?_
  split_ifs <;> simp

/-- (c): `Σ_c m_{n,c}(I,J) = α_n(I)α_n(J) − [I = J] α_n(I)/N_n`, as two inequalities. -/
theorem sum_mfin_le (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (I J : Lab b k) :
    ∑ c, mfin χ κ k c I J ≤ αfin κ k I * αfin κ k J := by
  unfold mfin αfin
  rw [← Finset.sum_div, blockSum_sum, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right (blockSum_le (fun i j => ?_) _ _ _) (by positivity)
  rw [sum_adj]
  split_ifs <;> norm_num

theorem sum_mfin_ge (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (I J : Lab b k) :
    αfin κ k I * αfin κ k J - 1 / (Fintype.card V : ℝ) ≤ ∑ c, mfin χ κ k c I J := by
  unfold mfin αfin
  rw [← Finset.sum_div, blockSum_sum, div_mul_div_comm, ← sq]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
  have key : (cnt (fun v => trunc k (κ v)) I : ℝ) * cnt (fun v => trunc k (κ v)) J -
      Fintype.card V ≤ blockSum (fun i j => ∑ c, adj χ c i j) (fun v => trunc k (κ v)) I J := by
    rw [← sum_ind2]
    unfold blockSum
    have hcard : (Fintype.card V : ℝ) = ∑ i : V, ∑ j : V, if i = j then (1 : ℝ) else 0 := by
      simp
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [sum_adj]
    split_ifs <;> norm_num
  have h1 : 1 / (Fintype.card V : ℝ) = (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
    field_simp
  rw [h1, ← sub_div]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- (d): `Σ_J m_{n,c}(I,J) = α_n(I) · d_n/N_n` (balance). -/
theorem sum_mfin_right {d : ℕ} {χ : Colouring V} (hχ : Balanced d χ) (κ : V → Dig b) (k : ℕ)
    (c : Fin 6) (I : Lab b k) :
    ∑ J, mfin χ κ k c I J = αfin κ k I * (d / Fintype.card V) := by
  unfold mfin αfin
  rw [← Finset.sum_div, sum_blockSum_right]
  simp only [sum_adj_right hχ]
  have h1 : ∑ i : V, (if trunc k (κ i) = I then (d : ℝ) else 0) =
      (cnt (fun v => trunc k (κ v)) I : ℝ) * d := by
    rw [cnt_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h1]
  ring

/-- (e): the closed-walk sum of the steppings in terms of the statistics. -/
theorem wsum_step [Nonempty V] (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (a : Fin 6 → Fin 6) :
    wsum (fun t => step (adj χ (a t)) (fun v => trunc k (κ v))) =
      (Fintype.card V : ℝ) ^ 6 * Tsum (αfin κ k) (mfin χ κ k) a := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := sum_walk_fiber (fun v => trunc k (κ v))
    (fun t I J => blockSum (adj χ (a t)) (fun v => trunc k (κ v)) I J /
      ((cnt (fun v => trunc k (κ v)) I : ℝ) * cnt (fun v => trunc k (κ v)) J))
  unfold wsum Tsum
  rw [show (∑ i : Fin 6 → V, ∏ t, step (adj χ (a t)) (fun v => trunc k (κ v)) (i t) (i (t + 1))) =
    _ from h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 : ∏ t, (cnt (fun v => trunc k (κ v)) (J t) : ℝ) =
      (Fintype.card V : ℝ) ^ 6 * ∏ t, αfin κ k (J t) := by
    have : ∀ t, (cnt (fun v => trunc k (κ v)) (J t) : ℝ) =
        (Fintype.card V : ℝ) * αfin κ k (J t) := by
      intro t
      unfold αfin
      field_simp
    simp only [this]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∀ t, blockSum (adj χ (a t)) (fun v => trunc k (κ v)) (J t) (J (t + 1)) /
      ((cnt (fun v => trunc k (κ v)) (J t) : ℝ) * cnt (fun v => trunc k (κ v)) (J (t + 1))) =
      mfin χ κ k (a t) (J t) (J (t + 1)) / (αfin κ k (J t) * αfin κ k (J (t + 1))) := by
    intro t
    unfold mfin αfin
    rw [div_mul_div_comm, ← sq, div_div_div_cancel_right₀ (pow_ne_zero 2 hN)]
  simp only [h1, h2]
  ring

/-- (f): `cost_{χ_n}(ξ∘ℓ_{n,k}; A) = Σ_c Σ_{I,J∈𝕀_k} m_{n,c}(I,J) q^A_c(ξ(I), ξ(J))`. -/
theorem cost_eq_sum_mfin (χ : Colouring V) (κ : V → Dig b) (k : ℕ) (ξ : Lab b k → ℝ)
    (A : Finset (Fin 6)) :
    cost χ (fun v => ξ (trunc k (κ v))) A =
      ∑ c, ∑ I, ∑ J, mfin χ κ k c I J * q A c (ξ I) (ξ J) := by
  rw [cost_comp χ (fun v => trunc k (κ v)) ξ A, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold mfin
  ring

end Stats

end Erdos811.Lim
