/-
The proof of Theorem 4.2 (P′; paper `rainbow_c6.tex`, `thm:Pprime`, proof at the end of §8), with the cubes
as hypotheses: `pprime_of_noConfig : (∀ cd ∈ reps, NoConfig cd) → Pprime`.

`NoConfig cd` says that no configuration of the hypotheses of Proposition 8.3 (`prop:cube-sound`) exists
for the representative `cd`: a rainbow-free, 6-covering, non-split family of balanced words in which every
pair is sc, with two words `u, v` whose table has support exactly `cd.Q`, and (case (ii)) every pair has
two common splits.  It is proved from a certificate by `noConfig_of_checkCube`
(`Erdos811/Pprime/Sound.lean`).

The case split (paper §8.2): (i) some pair has `cs = 1`; (ii) no pair has `cs = 1` and some pair has
`cs = 2`, so every pair has `cs ≥ 2`; (iii) every pair has `cs ≥ 3`, hence (Lemma 8.1) one of the shapes,
and Lemma K applies.  In cases (i) and (ii) an element of `Γ` maps the support of `(u, v)` onto a
representative (Lemma 8.1), and the hypotheses pass to the renamed family (Lemma 4.4).
-/
import Mathlib
import Erdos811.ThmA.Inputs
import Erdos811.Pprime.Symm
import Erdos811.Pprime.EnumLemma
import Erdos811.Pprime.LemmaK

open MeasureTheory

namespace Erdos811.Pp

/-- No configuration of the cube of `cd` exists (the hypotheses of Proposition 8.3, `prop:cube-sound`,
with `supp D_uv = cd.Q`). -/
def NoConfig (cd : CubeData) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)),
    (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J → Covering μ 6 J →
    (∀ p ∈ J, ∀ q ∈ J, IsSC μ p q) → ¬ IsSplitFamily μ J →
    ∀ u ∈ J, ∀ v ∈ J, (∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ cd.Q) →
    (cd.two = true → ∀ p ∈ J, ∀ q ∈ J, TwoSplits μ p q) → False

/-- **Theorem 4.2 (P′)**, from the 171 cubes. -/
theorem pprime_of_noConfig (h : ∀ cd ∈ reps, NoConfig cd) : Pprime := by
  intro Ω _ μ _ J hbal hrf hcov hsc
  by_contra hns
  have hmask : ∀ p ∈ J, ∀ q ∈ J, ∃ m < 20, inMaskAll m (suppB μ p q) = true := by
    intro p hp q hq
    obtain ⟨m, hm, hmask⟩ := isSC_iff_mask.mp (hsc p hp q hq)
    exact ⟨m, hm, inMaskAll_suppB.mpr hmask⟩
  have hcls : ∀ p ∈ J, ∀ q ∈ J, _ := fun p hp q hq =>
    enum_classify (suppB μ p q) (hmask p hp q hq) (validB_suppB (hbal p hp) (hbal q hq))
  -- cases (i) and (ii): rename the colours so that the support of `(u, v)` is a representative
  have apply_rep : ∀ u ∈ J, ∀ v ∈ J, (csB (suppB μ u v) = 1 ∨ csB (suppB μ u v) = 2) →
      (csB (suppB μ u v) = 2 → ∀ p ∈ J, ∀ q ∈ J, TwoSplits μ p q) → False := by
    intro u hu v hv h12 htwo
    obtain ⟨cd, hcd, π0, hinj, e, himg, hflag⟩ := (hcls u hu v hv).1 h12
    let π : Equiv.Perm (Fin 6) :=
      Equiv.ofBijective π0 ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hu' : (if e then π ∘ v else π ∘ u) ∈ permFam π J := by
      cases e
      · exact mem_permFam π hu
      · exact mem_permFam π hv
    have hv' : (if e then π ∘ u else π ∘ v) ∈ permFam π J := by
      cases e
      · exact mem_permFam π hv
      · exact mem_permFam π hu
    refine h cd hcd Ω μ (permFam π J) (balanced_permFam π hbal) (rainbowFree_permFam π hrf)
      (covering_permFam π hcov) (isSC_permFam π hsc) (fun hs => hns (isSplitFamily_of_permFam π hs))
      _ hu' _ hv' ?_ ?_
    · intro a b
      have h1 := congrFun (congrFun (suppB_perm (μ := μ) π u v e) a) b
      have h2 : img (⇑π) e (suppB μ u v) = repSupp cd := himg
      rw [h2] at h1
      rw [← suppB_eq_true, h1]
      simp [repSupp]
    · intro ht
      rw [hflag] at ht
      exact twoSplits_permFam π (htwo (of_decide_eq_true ht))
  by_cases h1 : ∃ u ∈ J, ∃ v ∈ J, csB (suppB μ u v) = 1
  · obtain ⟨u, hu, v, hv, h⟩ := h1
    exact apply_rep u hu v hv (Or.inl h) (fun h2 => by omega)
  by_cases h2 : ∃ u ∈ J, ∃ v ∈ J, csB (suppB μ u v) = 2
  · obtain ⟨u, hu, v, hv, h⟩ := h2
    refine apply_rep u hu v hv (Or.inr h) (fun _ p hp q hq => twoSplits_of_csB ?_)
    have h3 := one_le_csB (hsc p hp q hq)
    have h4 : csB (suppB μ p q) ≠ 1 := fun h' => h1 ⟨p, hp, q, hq, h'⟩
    omega
  -- case (iii): every pair has three or more common splits
  have hne : J.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hns (hne ▸ isSplitFamily_empty)
  refine lemmaK hbal hcov hne fun p hp q hq => (hcls p hp q hq).2 ?_
  have h3 := one_le_csB (hsc p hp q hq)
  have h4 : csB (suppB μ p q) ≠ 1 := fun h' => h1 ⟨p, hp, q, hq, h'⟩
  have h5 : csB (suppB μ p q) ≠ 2 := fun h' => h2 ⟨p, hp, q, hq, h'⟩
  omega

end Erdos811.Pp
