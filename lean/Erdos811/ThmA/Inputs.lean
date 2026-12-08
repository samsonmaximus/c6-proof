/-
The two finite inputs of Theorem A (`prover/proofs/TOP_v2.md` §1.4; `paper/rainbow_c6.tex`,
Theorem `thm:Pprime` and Definition `def:Qdet`), as propositions over the definitions of
`Erdos811/Words.lean`.

* `Pprime` : TOP_v2 line 81, paper Theorem 4.2 (P′);
* `Qdet 𝒢` : TOP_v2 lines 84–85 (Q′_det(𝒢));
* `PQ 𝒢`   : TOP_v2 lines 87–88 ((PQ)(𝒢)), with `pq_of_Pprime_Qdet : Pprime → Qdet 𝒢 → PQ 𝒢`.

Universe.  The probability space ranges over `Ω : Type` (universe 0).  This is the weakest form of
the hypotheses that Theorem A can use: the sample spaces `I × (Fin m → I)` of
`Erdos811/ThmA/Sample.lean` live in `Type`.  A theorem proved for `Ω : Type*` (as the certificate
theorems of `Erdos811/Engine/Final.lean` and `Erdos811/Cert/`) specialises to `Ω : Type`, so it can
be used to prove `Pprime` or `Qdet 𝒢` as stated here.

The measure is assumed to be a probability measure (`[IsProbabilityMeasure μ]`), as in the sources
("on a probability space").  For a non-empty family of balanced words this is automatic
(`IsBalancedWord.isProbabilityMeasure` below); having it as a hypothesis makes `Pprime` and `Qdet 𝒢`
(formally) easier to prove and is what Theorem A supplies.
-/
import Erdos811.Words

open MeasureTheory

namespace Erdos811

/-- **P′** (TOP_v2 §1.4, line 81; paper Theorem 4.2, label `thm:Pprime`): "A rainbow-free,
6-covering family of balanced words on a probability space in which every pair is sc is split."

The family `J` is any set of words (not assumed finite, as in the source: REF_46 §0, "P′ needs
neither *finite* nor *averaging*"). -/
def Pprime : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)),
    (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J → Covering μ 6 J →
    (∀ p ∈ J, ∀ q ∈ J, IsSC μ p q) → IsSplitFamily μ J

/-- **Q′_det(𝒢)** (TOP_v2 §1.4, lines 84–85; paper Definition `def:Qdet`): "Every *finite*,
rainbow-free, 6-covering, 𝒢-averaging family of balanced words on a probability space has all its
pairs sc."

In the source 𝒢 is a finite set of triples `(k, g, κ)` with `κ > 0`; here `𝒢` is any set of
`AvgTriple`s, and the two conditions are hypotheses of `core_of_Pprime_Qdet`
(`Erdos811/ThmA/Main.lean`), where Lemma D′ needs them. -/
def Qdet (𝒢 : Set AvgTriple) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)),
    J.Finite → (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J → Covering μ 6 J →
    Averaging μ 𝒢 J → ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q

/-- **(PQ)(𝒢)** (TOP_v2 §1.4, lines 87–88): "Every finite, rainbow-free, 6-covering, 𝒢-averaging
family of balanced words on a probability space is split." -/
def PQ (𝒢 : Set AvgTriple) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)),
    J.Finite → (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J → Covering μ 6 J →
    Averaging μ 𝒢 J → IsSplitFamily μ J

/-- TOP_v2 §1.4, line 90: "`P′ ∧ Q′_det(𝒢) ⟹ (PQ)(𝒢)`, trivially." -/
theorem pq_of_Pprime_Qdet {𝒢 : Set AvgTriple} (hP : Pprime) (hQ : Qdet 𝒢) : PQ 𝒢 :=
  fun Ω _ μ _ J hfin hbal hrf hcov havg =>
    hP Ω μ J hbal hrf hcov (hQ Ω μ J hfin hbal hrf hcov havg)

/-! ### Sanity lemmas -/

section Sanity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A set of positive mass meets every set of full measure. -/
theorem exists_mem_of_measureReal_pos {S : Set Ω} (hS : 0 < μ.real S) {P : Ω → Prop}
    (hP : ∀ᵐ x ∂μ, P x) : ∃ x ∈ S, P x := by
  by_contra hne
  have hsub : S ⊆ {x | ¬ P x} := fun x hx hPx => hne ⟨x, hx, hPx⟩
  have h0 : μ S = 0 := measure_mono_null hsub (ae_iff.mp hP)
  rw [measureReal_def, h0] at hS
  simp at hS

/-- The conclusion of `Qdet` holds for every split family: in a split family every pair is sc.
(So `Qdet 𝒢` is implied by `PQ 𝒢`, and the conclusions of `Pprime` and `Qdet` are compatible.) -/
theorem IsSplitFamily.isSC {J : Set (Ω → Fin 6)} (h : IsSplitFamily μ J) {p q : Ω → Fin 6}
    (hp : p ∈ J) (hq : q ∈ J) : IsSC μ p q := by
  obtain ⟨R, B, -, hB, hJ⟩ := h
  have key : (∀ᵐ x ∂μ, (p x ∈ B ↔ q x ∈ B)) ∨ (∀ᵐ x ∂μ, ¬ (p x ∈ B ↔ q x ∈ B)) := by
    rcases hJ p hp with h1 | h1 <;> rcases hJ q hq with h2 | h2
    · left
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      exact hx1.trans hx2.symm
    · right
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_compl_iff] at hx1 hx2
      tauto
    · right
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_compl_iff] at hx1 hx2
      tauto
    · left
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_compl_iff] at hx1 hx2
      tauto
  refine ⟨B, hB, ?_⟩
  rcases key with hk | hk
  · left
    intro a b hab
    obtain ⟨x, ⟨hxa, hxb⟩, hx⟩ := exists_mem_of_measureReal_pos hab hk
    rwa [hxa, hxb] at hx
  · right
    intro a b hab
    obtain ⟨x, ⟨hxa, hxb⟩, hx⟩ := exists_mem_of_measureReal_pos hab hk
    rwa [hxa, hxb] at hx

/-- `PQ 𝒢` implies `Qdet 𝒢`. -/
theorem qdet_of_pq {𝒢 : Set AvgTriple} (h : PQ 𝒢) : Qdet 𝒢 :=
  fun Ω _ μ _ J hfin hbal hrf hcov havg _ hp _ hq =>
    (h Ω μ J hfin hbal hrf hcov havg).isSC hp hq

/-- TOP_v2 Proposition A.8, step (a) ("J has a pair that is not sc, hence a pair of record
`(u,v)`": J finite), as a way to prove `Qdet 𝒢`: it is enough that no finite, rainbow-free,
6-covering, 𝒢-averaging family of balanced words on a probability space has a pair of record.
(The certificate theorems of `Erdos811/Engine/Final.lean` have the hypothesis `IsRecord μ J u v`;
REF_48, finding F1.) -/
theorem qdet_of_no_record {𝒢 : Set AvgTriple}
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J : Set (Ω → Fin 6)), J.Finite → (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J →
      Covering μ 6 J → Averaging μ 𝒢 J → ∀ u v, ¬ IsRecord μ J u v) : Qdet 𝒢 := by
  intro Ω _ μ _ J hfin hbal hrf hcov havg p hp q hq
  by_contra hsc
  obtain ⟨u, v, huv⟩ := exists_record (μ := μ) hfin.toFinset
    ⟨p, hfin.mem_toFinset.mpr hp, q, hfin.mem_toFinset.mpr hq, hsc⟩
  rw [Set.Finite.coe_toFinset] at huv
  exact h Ω μ J hfin hbal hrf hcov havg u v huv

/-- Averaging for a larger set of triples is a stronger property of the family. -/
theorem Averaging.mono {𝒢 𝒢' : Set AvgTriple} (h : 𝒢 ⊆ 𝒢') {J : Set (Ω → Fin 6)}
    (hJ : Averaging μ 𝒢' J) : Averaging μ 𝒢 J :=
  fun t ht P hP => hJ t (h ht) P hP

/-- `Q′_det(𝒢)` gets weaker as `𝒢` grows (REF_46 §5: "taking 𝒢* too large is harmless"). -/
theorem Qdet.mono {𝒢 𝒢' : Set AvgTriple} (h : 𝒢 ⊆ 𝒢') (hQ : Qdet 𝒢) : Qdet 𝒢' :=
  fun Ω _ μ _ J hfin hbal hrf hcov havg => hQ Ω μ J hfin hbal hrf hcov (havg.mono h)

/-- The empty family is split (so `Pprime` and `Qdet` say nothing about it). -/
theorem isSplitFamily_empty : IsSplitFamily μ (∅ : Set (Ω → Fin 6)) :=
  ⟨∅, {0, 1, 2}, MeasurableSet.empty, by decide, fun _ h => absurd h (Set.notMem_empty _)⟩

/-- A balanced word exists only on a probability space: the six colour classes have mass `1/6`
each.  So the hypothesis `[IsProbabilityMeasure μ]` of `Pprime` and `Qdet` costs nothing for a
non-empty family. -/
theorem IsBalancedWord.isProbabilityMeasure {w : Ω → Fin 6} (hw : IsBalancedWord μ w) :
    IsProbabilityMeasure μ := by
  have hfin : ∀ a : Fin 6, μ (w ⁻¹' {a}) ≠ ⊤ := by
    intro a htop
    have := hw.2 a
    rw [measureReal_def, htop] at this
    norm_num at this
  have hval : ∀ a : Fin 6, μ (w ⁻¹' {a}) = ENNReal.ofReal (1 / 6) := by
    intro a
    rw [← hw.2 a, measureReal_def, ENNReal.ofReal_toReal (hfin a)]
  have hU : (⋃ a ∈ (Finset.univ : Finset (Fin 6)), w ⁻¹' {a}) = Set.univ := by
    ext x; simp
  have hd : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun a => w ⁻¹' {a}) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x hx hx' => hab (hx.symm.trans hx')
  refine ⟨?_⟩
  rw [← hU, measure_biUnion_finset hd fun a _ => hw.1 (measurableSet_singleton a)]
  simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((6 : ℕ) : ENNReal) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end Sanity

end Erdos811
