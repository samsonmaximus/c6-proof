/-
Class 10125, the whole of `𝒟(S)` (REF_50 `Check3.lean`, `no_record_c10125_full`): the six files of
`Erdos811/Cert/AvgC10125.lean` cover the region `D(4,4) ≥ D(5,5)`; the other half is its image
under the transposition `(4 5)` of the colours, which fixes the support and `g_AW` (paper §6.3:
"the certificates carry the order of §5.7").
-/
import Erdos811.Cert.AvgC10125
import Erdos811.Sym

open MeasureTheory Erdos811.Engine

namespace Erdos811.Cert

/-- **Class 10125, all tables with this support** (average word).  A rainbow-free, 2-covering,
`𝒢`-averaging family of balanced words with `(2, g_AW, 1/50) ∈ 𝒢` has no pair of record whose
table has support `c10125Support`. -/
theorem no_record_c10125_full {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w)
    (hrf : RainbowFree μ J) (hcov : Covering μ 2 J) (𝒢 : Set AvgTriple) (havg : Averaging μ 𝒢 J)
    (h𝒢 : (⟨2, g2 gAW, 1 / 50⟩ : AvgTriple) ∈ 𝒢) (u v : Ω → Fin 6) (hrec : IsRecord μ J u v) :
    ¬ ∀ a b : Fin 6, 0 < table μ u v a b ↔ (a, b) ∈ c10125Support := by
  intro hS
  by_cases h45 : table μ u v 5 5 ≤ table μ u v 4 4
  · exact no_record_c10125 μ J hbal hrf hcov 𝒢 havg h𝒢 u v hrec hS h45
  · let π : Equiv.Perm (Fin 6) := Equiv.swap 4 5
    have hinv : ∀ a b : Fin 6, (π.symm a, π.symm b) ∈ c10125Support ↔ (a, b) ∈ c10125Support := by
      decide
    refine no_record_c10125 μ ((fun w => π ∘ w) '' J) (balanced_image π hbal)
      (rainbowFree_perm π hrf) (covering_perm π hcov) {⟨2, g2 gAW, 1 / 50⟩} ?_ rfl (π ∘ u)
      (π ∘ v) (isRecord_perm π hrec) ?_ ?_
    · have h1 : Averaging μ {(⟨2, g2 gAW, 1 / 50⟩ : AvgTriple).rename π} J := by
        rw [gAW_rename]
        exact Averaging.mono (Set.singleton_subset_iff.mpr h𝒢) havg
      exact averaging_image _ π h1
    · intro a b
      rw [table_perm', hS, hinv]
    · rw [table_perm', table_perm']
      have e4 : π.symm 4 = 5 := by decide
      have e5 : π.symm 5 = 4 := by decide
      rw [e4, e5]
      exact le_of_lt (not_le.mp h45)

end Erdos811.Cert
