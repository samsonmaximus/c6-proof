/-
P′: renaming the colours (paper `rainbow_c6.tex`, Lemma 4.4 `lem:sym`, for the hypotheses of §8).  For a
permutation `π` of the colours, `π J = {π ∘ w : w ∈ J}`.  Balance, rainbow-freeness, covering, sc,
"at least two common splits" pass from `J` to `π J`, splitness from `π J` to `J`, and the support of
`(π ∘ p, π ∘ q)` is the image of the support of `(p, q)`.
-/
import Mathlib
import Erdos811.Words
import Erdos811.Pprime.Basic

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Pp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (π : Equiv.Perm (Fin 6))

/-- `π J`. -/
def permFam (J : Set (Ω → Fin 6)) : Set (Ω → Fin 6) := (fun w => π ∘ w) '' J

theorem perm_eq_iff {x y : Fin 6} : π x = y ↔ x = π.symm y :=
  ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩

theorem mem_permFam {J : Set (Ω → Fin 6)} {w : Ω → Fin 6} (hw : w ∈ J) : π ∘ w ∈ permFam π J :=
  ⟨w, hw, rfl⟩

theorem setOf_perm_eq {p : Ω → Fin 6} (a : Fin 6) : {x | π (p x) = a} = {x | p x = π.symm a} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact perm_eq_iff π

theorem table_perm (p q : Ω → Fin 6) (a b : Fin 6) :
    table μ (π ∘ p) (π ∘ q) a b = table μ p q (π.symm a) (π.symm b) := by
  unfold table
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  rw [perm_eq_iff, perm_eq_iff]

theorem isBalancedWord_perm {w : Ω → Fin 6} (hw : IsBalancedWord μ w) :
    IsBalancedWord μ (π ∘ w) := by
  refine ⟨(measurable_of_finite π).comp hw.1, fun a => ?_⟩
  have : (π ∘ w) ⁻¹' {a} = w ⁻¹' {π.symm a} := by
    ext x
    simp [perm_eq_iff]
  rw [this, hw.2]

variable {J : Set (Ω → Fin 6)}

theorem balanced_permFam (h : ∀ w ∈ J, IsBalancedWord μ w) :
    ∀ w ∈ permFam π J, IsBalancedWord μ w := by
  rintro _ ⟨w, hw, rfl⟩
  exact isBalancedWord_perm π (h w hw)

theorem rainbowFree_permFam (h : RainbowFree μ J) : RainbowFree μ (permFam π J) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨s, hs, rfl⟩ a b c d e f hnd ⟨h1, h2, h3⟩
  rw [table_perm] at h1 h2 h3
  have hnd' : [π.symm a, π.symm b, π.symm c, π.symm d, π.symm e, π.symm f].Nodup := by
    have := hnd.map π.symm.injective
    simpa using this
  exact h p hp q hq s hs _ _ _ _ _ _ hnd' ⟨h1, h2, h3⟩

theorem covering_permFam {d : ℕ} (h : Covering μ d J) : Covering μ d (permFam π J) := by
  intro n hn P' hP' σ' hpos a'
  choose P hPJ hPeq using hP'
  have hset : {x | ∀ i, P' i x = σ' i} = {x | ∀ i, P i x = π.symm (σ' i)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    rw [← hPeq i]
    exact perm_eq_iff π
  rw [hset] at hpos
  obtain ⟨w, hw, hwpos⟩ := h n hn P hPJ (fun i => π.symm (σ' i)) hpos (π.symm a')
  refine ⟨π ∘ w, mem_permFam π hw, ?_⟩
  have hset' : {x | (∀ i, P' i x = σ' i) ∧ (π ∘ w) x = a'} =
      {x | (∀ i, P i x = π.symm (σ' i)) ∧ w x = π.symm a'} := by
    ext x
    have := congrArg (x ∈ ·) hset
    simp only [eq_iff_iff, Set.mem_ofPred_eq] at this ⊢
    rw [this, Function.comp_apply, perm_eq_iff]
  rw [hset']
  exact hwpos

theorem mem_map_perm {B : Finset (Fin 6)} {a : Fin 6} :
    a ∈ B.map π.toEmbedding ↔ π.symm a ∈ B := by
  simp [Finset.mem_map_equiv]

theorem fitsB_perm {p q : Ω → Fin 6} {B : Finset (Fin 6)} (h : FitsB μ p q B) :
    FitsB μ (π ∘ p) (π ∘ q) (B.map π.toEmbedding) := by
  rcases h with h | h
  · left
    intro a b hab
    rw [table_perm] at hab
    rw [mem_map_perm, mem_map_perm]
    exact h _ _ hab
  · right
    intro a b hab
    rw [table_perm] at hab
    rw [mem_map_perm, mem_map_perm]
    exact h _ _ hab

theorem isSC_perm {p q : Ω → Fin 6} (h : IsSC μ p q) : IsSC μ (π ∘ p) (π ∘ q) := by
  obtain ⟨B, hB, hf⟩ := h
  refine ⟨B.map π.toEmbedding, by simp [hB], ?_⟩
  exact fitsB_perm π hf

theorem isSC_permFam (h : ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q) :
    ∀ p ∈ permFam π J, ∀ q ∈ permFam π J, IsSC μ p q := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact isSC_perm π (h p hp q hq)

theorem map_compl_perm (B : Finset (Fin 6)) :
    (B.map π.toEmbedding)ᶜ = Bᶜ.map π.toEmbedding := by
  ext a
  simp only [Finset.mem_compl, mem_map_perm]

theorem twoSplits_perm {p q : Ω → Fin 6} (h : TwoSplits μ p q) :
    TwoSplits μ (π ∘ p) (π ∘ q) := by
  obtain ⟨B₁, B₂, h1, h2, hne1, hne2, hf1, hf2⟩ := h
  refine ⟨B₁.map π.toEmbedding, B₂.map π.toEmbedding, by simp [h1], by simp [h2], ?_, ?_,
    fitsB_perm π hf1, fitsB_perm π hf2⟩
  · intro he
    exact hne1 (Finset.map_injective _ he)
  · intro he
    rw [map_compl_perm] at he
    exact hne2 (Finset.map_injective _ he)

theorem twoSplits_permFam (h : ∀ p ∈ J, ∀ q ∈ J, TwoSplits μ p q) :
    ∀ p ∈ permFam π J, ∀ q ∈ permFam π J, TwoSplits μ p q := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact twoSplits_perm π (h p hp q hq)

theorem isSplitFamily_of_permFam (h : IsSplitFamily μ (permFam π J)) : IsSplitFamily μ J := by
  obtain ⟨R, B, hR, hB, hJ⟩ := h
  refine ⟨R, B.map π.symm.toEmbedding, hR, by simp [hB], fun w hw => ?_⟩
  have : w ⁻¹' (↑(B.map π.symm.toEmbedding) : Set (Fin 6)) = (π ∘ w) ⁻¹' (↑B : Set (Fin 6)) := by
    ext x
    simp
  rw [this]
  exact hJ _ (mem_permFam π hw)

/-- The support of `(π ∘ p, π ∘ q)` is the image of the support of `(p, q)`; the support of
`(π ∘ q, π ∘ p)` is the image of the transposed support (`e = true`). -/
theorem suppB_perm (p q : Ω → Fin 6) (e : Bool) :
    suppB μ (if e then π ∘ q else π ∘ p) (if e then π ∘ p else π ∘ q) =
      img π e (suppB μ p q) := by
  funext a' b'
  apply Bool.eq_iff_iff.mpr
  simp only [img, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(π.symm a', π.symm b'), mem_allCells _, ⟨by simp, by simp⟩, ?_⟩
    cases e
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      rw [suppB_eq_true, table_perm] at h
      exact suppB_eq_true.mpr h
    · simp only [ite_true] at h ⊢
      rw [suppB_eq_true, table_perm, table_comm] at h
      exact suppB_eq_true.mpr h
  · rintro ⟨c, -, ⟨h1, h2⟩, h⟩
    subst h1 h2
    cases e
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      rw [suppB_eq_true, table_perm]
      simpa using suppB_eq_true.mp h
    · simp only [ite_true] at h ⊢
      rw [suppB_eq_true, table_perm, table_comm]
      simpa using suppB_eq_true.mp h

end Erdos811.Pp
