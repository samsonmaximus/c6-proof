/-
TOP_v2 A.10: **Theorem A** (`Core` from P′ and Q′_det(𝒢), without Theorem R) and its corollary.

* `ThmA.volume_not_good_le`: for a normalised colour-graphon with (B2), (B3), the sample family
  `fam G y` with columns `y : ι → I` fails to be balanced, rainbow-free, 6-covering and 𝒢-averaging
  with probability at most `covBound 6 m + avgBound 𝒢 m` (`m = card ι`), which tends to 0;
  `ThmA.volume_not_split_le`: hence, under (PQ)(𝒢), it fails to be split with at most that
  probability;
* `ThmA.exists_admissible_family`: the hypotheses of `Qdet 𝒢` and `PQ 𝒢` are satisfiable;
* `core_of_PQ`: Theorem A;
* `core_of_Pprime_Qdet`: Corollary A (a);
* `erdos811_C6_of_Pprime_Qdet`: with Theorem LIM, Theorem L5 and the rounding
  (`erdos811_C6_of_Core`, `Erdos811/Lim/Main.lean`), the statement of `erdos811_C6`.

Side conditions on `𝒢`: finite, and `κ > 0` for every triple.  These are what Lemma D′ needs (union
bound over `𝒢`; Markov's inequality at level `Ḡ + M + κλ` needs `κλ > 0`).  No condition on `k` or
`g`.
-/
import Erdos811.ThmA.Inputs
import Erdos811.ThmA.Normalize
import Erdos811.ThmA.RainbowFree
import Erdos811.ThmA.Covering
import Erdos811.ThmA.Averaging
import Erdos811.ThmA.Closing
import Erdos811.Lim.Main

open Finset MeasureTheory Filter Topology
open scoped unitInterval

namespace Erdos811

namespace ThmA

theorem measureReal_not_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : α → Prop}
    (h : ∀ᵐ y ∂μ, P y) : μ.real {y | ¬ P y} = 0 := by
  rw [measureReal_def, ae_iff.mp h]
  rfl

/-- TOP_v2 A.10, the body of the proof of Theorem A for one sample size: the sample family fails
to be "a finite family of balanced words […], rainbow-free, 6-covering and 𝒢-averaging" with
probability at most `covBound 6 m + avgBound 𝒢 m` (outer measure).  The exceptional sets are those
of A.3 (balance, null), Lemma A′ (rainbow-free, null), Lemma C′ with `d = 6` and Lemma D′ (ii). -/
theorem volume_not_good_le {G : ColourGraphon} (hsum : ∀ p, ∑ c, G.W c p = 1) (h2 : G.B2)
    (h3 : G.B3) (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ)
    {ι : Type} [Fintype ι] [DecidableEq ι] :
    (volume : Measure (ι → I)).real
        {y | ¬ ((∀ w ∈ fam G y, IsBalancedWord (volume : Measure (Row ι)) w) ∧
          RainbowFree (volume : Measure (Row ι)) (fam G y) ∧
          Covering (volume : Measure (Row ι)) 6 (fam G y) ∧
          Averaging (volume : Measure (Row ι)) (↑F : Set AvgTriple) (fam G y))} ≤
      covBound 6 (Fintype.card ι) + avgBound F (Fintype.card ι) := by
  have hsub : {y : ι → I | ¬ ((∀ w ∈ fam G y, IsBalancedWord (volume : Measure (Row ι)) w) ∧
        RainbowFree (volume : Measure (Row ι)) (fam G y) ∧
        Covering (volume : Measure (Row ι)) 6 (fam G y) ∧
        Averaging (volume : Measure (Row ι)) (↑F : Set AvgTriple) (fam G y))} ⊆
      (({y | ¬ ∀ w ∈ fam G y, IsBalancedWord (volume : Measure (Row ι)) w} ∪
        {y | ¬ RainbowFree (volume : Measure (Row ι)) (fam G y)}) ∪
        {y | ¬ Covering (volume : Measure (Row ι)) 6 (fam G y)}) ∪
        {y | ¬ Averaging (volume : Measure (Row ι)) (↑F : Set AvgTriple) (fam G y)} := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨⟨⟨hbal, hrf⟩, hcov⟩, havg⟩ := hnot
    exact hy ⟨hbal, hrf, hcov, havg⟩
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_union_le _ _) (add_le_add ?_ (volume_not_averaging_le hsum h2 F hκ))
  refine le_trans (measureReal_union_le _ _) ?_
  have h0 : (volume : Measure (ι → I)).real
      ({y | ¬ ∀ w ∈ fam G y, IsBalancedWord (volume : Measure (Row ι)) w} ∪
        {y | ¬ RainbowFree (volume : Measure (Row ι)) (fam G y)}) ≤ 0 := by
    refine le_trans (measureReal_union_le _ _) ?_
    rw [measureReal_not_of_ae (ae_balanced hsum h2), measureReal_not_of_ae (ae_rainbowFree hsum h3),
      add_zero]
  linarith [volume_not_covering_le (ι := ι) hsum h2 6]

/-- Under (PQ)(𝒢), the sample fails to be split with probability at most
`covBound 6 m + avgBound 𝒢 m`.  ("By (PQ)(𝒢) it is split.") -/
theorem volume_not_split_le {G : ColourGraphon} (hsum : ∀ p, ∑ c, G.W c p = 1) (h2 : G.B2)
    (h3 : G.B3) (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ) (hPQ : PQ (↑F : Set AvgTriple))
    {ι : Type} [Fintype ι] [DecidableEq ι] :
    (volume : Measure (ι → I)).real
        {y | ¬ IsSplitFamily (volume : Measure (Row ι)) (fam G y)} ≤
      covBound 6 (Fintype.card ι) + avgBound F (Fintype.card ι) := by
  have hsub : {y : ι → I | ¬ IsSplitFamily (volume : Measure (Row ι)) (fam G y)} ⊆
      {y | ¬ ((∀ w ∈ fam G y, IsBalancedWord (volume : Measure (Row ι)) w) ∧
        RainbowFree (volume : Measure (Row ι)) (fam G y) ∧
        Covering (volume : Measure (Row ι)) 6 (fam G y) ∧
        Averaging (volume : Measure (Row ι)) (↑F : Set AvgTriple) (fam G y))} := by
    rintro y hy ⟨hbal, hrf, hcov, havg⟩
    exact hy (hPQ (Row ι) volume (fam G y) (fam_finite G y) hbal hrf hcov havg)
  exact le_trans (measureReal_mono hsub (measure_ne_top _ _))
    (volume_not_good_le hsum h2 h3 F hκ)

theorem tendsto_bound (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ) :
    Tendsto (fun m : ℕ => covBound 6 (m + 1) + avgBound F (m + 1)) atTop (𝓝 0) := by
  have t1 := (tendsto_covBound 6).comp (tendsto_add_atTop_nat 1)
  have t2 := (tendsto_avgBound F hκ).comp (tendsto_add_atTop_nat 1)
  simpa using t1.add t2

/-- **Non-vacuity of the hypotheses of `Qdet` and `PQ`.**  For every finite set `𝒢` of triples with
`κ > 0` there is a non-empty finite family of balanced words on a probability space (in `Type`)
that is rainbow-free, 6-covering and 𝒢-averaging: a sample family of the split colour-graphon of
`Erdos811/Top/Sanity.lean`.  (So `Qdet 𝒢` and `PQ 𝒢` are not true for lack of such families.) -/
theorem exists_admissible_family (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (J : Set (Ω → Fin 6)), J.Finite ∧ J.Nonempty ∧ (∀ w ∈ J, IsBalancedWord μ w) ∧
        RainbowFree μ J ∧ Covering μ 6 J ∧ Averaging μ (↑F : Set AvgTriple) J := by
  obtain ⟨G₀, h1, h2, h3, -⟩ := exists_B1_B2_B3_isSplit
  have hsum := normalize_sum G₀
  have h2' := normalize_B2 G₀ h1 h2
  have h3' := normalize_B3 G₀ h1 h3
  obtain ⟨m, hm⟩ :=
    ((tendsto_bound F hκ).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  have hle := volume_not_good_le hsum h2' h3' F hκ (ι := Fin (m + 1))
  rw [Fintype.card_fin] at hle
  by_contra hcon
  have huniv : {y : Fin (m + 1) → I |
      ¬ ((∀ w ∈ fam (normalize G₀) y, IsBalancedWord (volume : Measure (Row (Fin (m + 1)))) w) ∧
        RainbowFree (volume : Measure (Row (Fin (m + 1)))) (fam (normalize G₀) y) ∧
        Covering (volume : Measure (Row (Fin (m + 1)))) 6 (fam (normalize G₀) y) ∧
        Averaging (volume : Measure (Row (Fin (m + 1)))) (↑F : Set AvgTriple)
          (fam (normalize G₀) y))} = Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rintro ⟨hbal, hrf, hcov, havg⟩
    exact hcon ⟨Row (Fin (m + 1)), inferInstance, volume, inferInstance, fam (normalize G₀) y,
      fam_finite _ y, ⟨word (normalize G₀) y 0, 0, rfl⟩, hbal, hrf, hcov, havg⟩
  rw [huniv, probReal_univ] at hle
  linarith

end ThmA

open ThmA

/-- TOP_v2 A.10, **Theorem A** (Core from P′ and Q′, without Theorem R): "Let 𝒢 be a finite set of
triples and assume (PQ)(𝒢).  Then Core holds: every colour-graphon satisfying (B1)–(B3) is
split."  (`κ > 0` for every triple of `𝒢`, as in the definition of a triple in TOP_v2 §1.3.) -/
theorem core_of_PQ (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ)
    (hPQ : PQ (↑F : Set AvgTriple)) : Core := by
  intro G h1 h2 h3
  refine isSplit_of_normalize G h1 ?_
  have hsum := normalize_sum G
  have h2' := normalize_B2 G h1 h2
  have h3' := normalize_B3 G h1 h3
  refine isSplit_of_samples hsum fun M => ?_
  obtain ⟨M', hM'⟩ :=
    ((tendsto_bound F hκ).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).exists_forall_of_atTop
  refine ⟨max M M', le_max_left _ _, ?_⟩
  have h := volume_not_split_le hsum h2' h3' F hκ hPQ (ι := Fin (max M M' + 1))
  rw [Fintype.card_fin] at h
  exact lt_of_le_of_lt h (hM' _ (le_max_right _ _))

/-- TOP_v2 A.10, **Corollary A (a)**: "`P′` and `Q′_det(𝒢)` for some finite 𝒢 imply Core."

Hypotheses on `𝒢`: it is finite and every triple has `κ > 0` (TOP_v2 §1.3: "a finite set of
triples `(k, g, κ)` with […] `κ > 0` rational"); both are used in Lemma D′ only. -/
theorem core_of_Pprime_Qdet (𝒢 : Set AvgTriple) (h𝒢 : 𝒢.Finite) (hκ : ∀ t ∈ 𝒢, 0 < t.κ) :
    Pprime → Qdet 𝒢 → Core := by
  intro hP hQ
  have hPQ : PQ (↑h𝒢.toFinset : Set AvgTriple) := by
    rw [Set.Finite.coe_toFinset]
    exact pq_of_Pprime_Qdet hP hQ
  exact core_of_PQ h𝒢.toFinset (fun t ht => hκ t (h𝒢.mem_toFinset.mp ht)) hPQ

/-- The target statement from the two finite inputs: if `P′` and `Q′_det(𝒢)` hold for a finite set
`𝒢` of triples with `κ > 0`, then every balanced 6-colouring of `K_{6d+1}`, `d` large, has a rainbow
6-cycle.  (`core_of_Pprime_Qdet`, then `erdos811_C6_of_Core`: Theorem LIM, the rounding and
Theorem L5.) -/
theorem erdos811_C6_of_Pprime_Qdet (𝒢 : Set AvgTriple) (h𝒢 : 𝒢.Finite) (hκ : ∀ t ∈ 𝒢, 0 < t.κ)
    (hP : Pprime) (hQ : Qdet 𝒢) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  erdos811_C6_of_Core (core_of_Pprime_Qdet 𝒢 h𝒢 hκ hP hQ)

/-- The conclusion of `erdos811_C6_of_Pprime_Qdet` is the statement of the target `erdos811_C6` of
`Statement.lean` (only the type of `erdos811_C6` is used). -/
example (𝒢 : Set AvgTriple) (h𝒢 : 𝒢.Finite) (hκ : ∀ t ∈ 𝒢, 0 < t.κ) (hP : Pprime) (hQ : Qdet 𝒢) :
    type_of% @erdos811_C6 := erdos811_C6_of_Pprime_Qdet 𝒢 h𝒢 hκ hP hQ

/- The same check on the kernel terms: the type of `erdos811_C6_of_Pprime_Qdet` is
`∀ 𝒢, 𝒢.Finite → (∀ t ∈ 𝒢, 0 < t.κ) → Pprime → Qdet 𝒢 → T` where `T` is, as an expression, the type
of `erdos811_C6`; and the type of `core_of_Pprime_Qdet` ends in `Pprime → Qdet 𝒢 → Core`.  (The
build fails here if the statements ever differ.) -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some target := env.find? ``Erdos811.erdos811_C6 | throwError "erdos811_C6 not found"
  let some thm := env.find? ``Erdos811.erdos811_C6_of_Pprime_Qdet | throwError "theorem not found"
  let some core := env.find? ``Erdos811.core_of_Pprime_Qdet | throwError "theorem not found"
  match thm.type with
  | .forallE _ _ (.forallE _ _ (.forallE _ _ (.forallE _ hP (.forallE _ hQ concl _) _) _) _) _ =>
    unless hP == mkConst ``Erdos811.Pprime do throwError "the 4th hypothesis is not `Pprime`"
    unless hQ.isAppOf ``Erdos811.Qdet do throwError "the 5th hypothesis is not `Qdet 𝒢`"
    unless concl == target.type do throwError "conclusion differs from the type of erdos811_C6"
  | _ => throwError "unexpected shape"
  match core.type with
  | .forallE _ _ (.forallE _ _ (.forallE _ _ (.forallE _ hP (.forallE _ hQ concl _) _) _) _) _ =>
    unless hP == mkConst ``Erdos811.Pprime do throwError "the 4th hypothesis is not `Pprime`"
    unless hQ.isAppOf ``Erdos811.Qdet do throwError "the 5th hypothesis is not `Qdet 𝒢`"
    unless concl == mkConst ``Erdos811.Core do throwError "the conclusion is not `Core`"
    logInfo "core_of_Pprime_Qdet : … → Pprime → Qdet 𝒢 → Core and erdos811_C6_of_Pprime_Qdet : … → Pprime → Qdet 𝒢 → (the statement of erdos811_C6), checked"
  | _ => throwError "unexpected shape"

end Erdos811
