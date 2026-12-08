/-
Class (b) is invariant under Γ (lane L-LEAN-Q2).

The diagonal and total support are transported by hand (a permutation `σ ⊆ S` becomes
`π σ π⁻¹`, or `π σ⁻¹ π⁻¹` with the transposition).  For the masks one finite check on concrete data
(`maskImageOk_eq`, `native_decide`): the preimage of each of the 20 masks under each of the 1440
elements of Γ is again one of the 20 masks.
-/
import Erdos811.Census.Gen

namespace Erdos811.Census

/-- The finite check behind `maskImage_check`, on the concrete lists `allGam` (the 1440 elements of
Γ), the 20 mask numbers and `allCells`. -/
def maskImageOk : Bool :=
  allGam.all fun g => (List.finRange 20).all fun k => (List.finRange 20).any fun k' =>
    allCells.all fun s => inMask k' s.1 s.2 == inMask k (act g s).1 (act g s).2

/-- `native_decide`: 1440 × 20 × at most 20 × 36 evaluations of `inMask`. -/
theorem maskImageOk_eq : maskImageOk = true := by native_decide

theorem mem_allGam (g : Gam) : g ∈ allGam := by
  obtain ⟨p, b⟩ := g
  exact List.mem_flatMap.2 ⟨p, mem_allPerms p, by cases b <;> simp⟩

/-- For every `g ∈ Γ` and every mask `k` there is a mask `k'` with `s ∈ k' ↔ g s ∈ k`. -/
theorem maskImage_check :
    ∀ g : Gam, ∀ k : Fin 20, ∃ k' : Fin 20, ∀ s : Cell,
      inMask k' s.1 s.2 = inMask k (act g s).1 (act g s).2 := by
  intro g k
  have h := maskImageOk_eq
  simp only [maskImageOk, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨k', -, hk'⟩ := h g (mem_allGam g) k (List.mem_finRange k)
  exact ⟨k', fun s => hk' s (mem_allCells s)⟩

theorem classB_gimg {S : Finset Cell} (hS : ClassB S) (g : Gam) : ClassB (gimg g S) := by
  obtain ⟨hd, ht, hn⟩ := hS
  obtain ⟨π, b⟩ := g
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [mem_gimg]
    cases b <;> simpa [act, ginv] using hd (π⁻¹ a)
  · intro s hs
    rw [mem_gimg] at hs
    obtain ⟨σ, h1, h2⟩ := ht _ hs
    cases b
    · simp only [act, ginv, Bool.false_eq_true, ↓reduceIte] at h1
      refine ⟨π * σ * π⁻¹, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        rw [h1]; simp
      · intro i
        rw [mem_gimg]
        simpa [act, ginv, Equiv.Perm.mul_apply] using h2 (π⁻¹ i)
    · simp only [act, ginv, ↓reduceIte] at h1
      refine ⟨π * σ⁻¹ * π⁻¹, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        rw [← h1]; simp
      · intro i
        rw [mem_gimg]
        have := h2 (σ⁻¹ (π⁻¹ i))
        simpa [act, ginv, Equiv.Perm.mul_apply] using this
  · intro k hsub
    obtain ⟨k', hk'⟩ := maskImage_check (π, b) k
    apply hn k'
    intro s hs
    have hs' : act (π, b) s ∈ gimg (π, b) S := by rw [mem_gimg, act_ginv_act]; exact hs
    have h2 := hsub hs'
    simp only [scMask, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
    rw [hk']; exact h2

end Erdos811.Census
