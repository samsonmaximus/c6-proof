/-
The assembly of `Q′_det(𝒢*)` from the case analysis (paper Definition 4.6, Theorem 5.10,
Theorem 6.2, Proposition 7.1), with the parts that are not formalized yet stated as three named
propositions:

* `ClassBCubesExcluded`        every cube record of `certifiedCubes` is excluded;
* `ClassBSinglesExcluded 𝒢`    the 82 + 352 single supports of class (b) are excluded (the 352 for
                               `𝒢`-averaging families);
* `ClassAExcluded 𝒢`           every support of class (a) is excluded for `𝒢`-averaging families.

`qdet_of_parts` proves `Qdet (Gstar base)` from them, for any list `base` of triples, through
`qdet_of_no_record` (TOP_v2 Proposition A.8 (a)), Birkhoff (`totalSupport_supp`), Lemma 4.5
(`Erdos811/Sym.lean`, `supp_actPair`), and `classB_complete` (lane L-LEAN-Q2).  With
`base = avgBase` (the 9 base triples of the averaging certificates of record,
`Erdos811/Census/AvgBase.lean`), `erdos811_C6_of_parts` gives the target statement from `Pprime`
and the three propositions.

How the propositions are meant to be discharged:
* `ClassBCubesExcluded`: by the batch theorems of the certified class (b) batches
  (`no_record_cube…`, Theorem 5.10), through `CubeBatchExcludes` and `cubeExcluded_of_batch`,
  and a check on concrete data that every record agrees (`cubeAgrees`) with a cube of a batch;
* `ClassBSinglesExcluded`: by the single-support certificates (Theorem 5.3; Theorem 6.2 for the
  352), possibly for a `Γ`-image of the listed support (`Excluded.gimg`, `ExcludedFor.gimg`) and
  through covers by regions (`Excluded.of_cover`);
* `ClassAExcluded`: by a completeness statement for class (a) like `classB_complete` and the
  class (a) certificates, transported by `ExcludedFor.gimg`.
-/
import Erdos811.Census.Complete
import Erdos811.Census.Excluded
import Erdos811.Census.AvgBase
import Erdos811.ThmA.Main

open MeasureTheory

namespace Erdos811.Census

open Erdos811.Engine

/-! ### The assembly (paper Theorem 6.2 and Proposition 7.1) -/

/-- No admissible, `𝒢`-averaging triple exists, for `𝒢` closed under renaming, given the three
propositions.  Paper Theorem 6.2's proof: the support `S` of the table of the pair of record has
total support and is not sc; if its diagonal is full it is of class (b), and `classB_complete`
gives `γ ∈ Γ` with `γ S` matching a certified cube or equal to a single support; `(πJ, γ(u,v))`
is admissible, `πJ` is `𝒢`-averaging and `supp (γ(u,v)) = γ S` (Lemma 4.5, Lemma 6.1);
otherwise `S` is of class (a). -/
theorem no_record_of_parts {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢)
    (hcub : ClassBCubesExcluded) (hsin : ClassBSinglesExcluded 𝒢) (hA : ClassAExcluded 𝒢)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6) (hadm : Admissible μ J u v)
    (havg : Averaging μ 𝒢 J) : False := by
  have hbal := hadm.2.1
  have hrec := hadm.2.2.2.2
  have hu := hbal u hrec.1
  have hv := hbal v hrec.2.1
  by_cases hd : ∀ a : Fin 6, (a, a) ∈ supp μ u v
  · obtain ⟨γ, hγ⟩ := classB_complete _ (classB_supp hu hv hrec.2.2.1 hd)
    have hadm' := hadm.act γ
    have havg' := averaging_perm h𝒢 γ.1 havg
    have hS' := supp_actPair (μ := μ) γ u v
    rcases hγ with ⟨c, hc, hm⟩ | hf | hs
    · exact hcub c hc Ω μ _ _ _ hadm' (by rw [table_mem_cubeTables, hS']; exact hm)
    · exact hsin.1 _ hf Ω μ _ _ _ hadm' hS'
    · exact hsin.2 _ hs Ω μ _ _ _ hadm' havg' hS'
  · refine hA (supp μ u v) ⟨?_, totalSupport_supp hu hv, not_isSC_iff.mp hrec.2.2.1⟩
      Ω μ J u v hadm havg rfl
    simpa only [not_forall] using hd

/-- `Q′_det(𝒢)` for every `𝒢` closed under renaming, from the three propositions. -/
theorem qdet_of_parts_of_stable {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢) :
    ClassBCubesExcluded → ClassBSinglesExcluded 𝒢 → ClassAExcluded 𝒢 → Qdet 𝒢 := by
  intro hcub hsin hA
  refine qdet_of_no_record fun Ω _ μ _ J hfin hbal hrf hcov havg u v hrec => ?_
  exact no_record_of_parts h𝒢 hcub hsin hA μ J u v ⟨hfin, hbal, hrf, hcov, hrec⟩ havg

/-- **`Q′_det(𝒢*)` from the case analysis** (paper Theorem 6.2 with the cover of
Proposition 7.1): for every list `base` of triples, `𝒢* = Gstar base` (all renamings of the base
triples). -/
theorem qdet_of_parts (base : List AvgTriple) :
    ClassBCubesExcluded → ClassBSinglesExcluded (Gstar base) → ClassAExcluded (Gstar base) →
      Qdet (Gstar base) :=
  qdet_of_parts_of_stable (Gstar_stable base)

/-- **The target from `P′` and the three propositions**, for `𝒢* = Gstar avgBase` (9 base
triples, `κ > 0` checked by `avgBase_pos`; at most 6,480 triples). -/
theorem erdos811_C6_of_parts (hP : Pprime) (hcub : ClassBCubesExcluded)
    (hsin : ClassBSinglesExcluded (Gstar avgBase)) (hA : ClassAExcluded (Gstar avgBase)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  erdos811_C6_of_Pprime_Qdet (Gstar avgBase) (Gstar_finite avgBase)
    (Gstar_pos avgBase avgBase_pos) hP (qdet_of_parts avgBase hcub hsin hA)

/-- The conclusion of `erdos811_C6_of_parts` is the statement of the target `erdos811_C6`. -/
example (hP : Pprime) (hcub : ClassBCubesExcluded)
    (hsin : ClassBSinglesExcluded (Gstar avgBase)) (hA : ClassAExcluded (Gstar avgBase)) :
    type_of% @erdos811_C6 := erdos811_C6_of_parts hP hcub hsin hA

/-! ### Sanity: the propositions are not trivially true or false -/

/-- `ClassA` and `ClassB` are disjoint and their union is every non-sc support with total
support. -/
theorem classA_or_classB {S : Finset Cell} (ht : TotalSupport S) (hn : ∀ k : Fin 20, ¬ S ⊆ scMask k) :
    (ClassA S ∨ ClassB S) ∧ ¬ (ClassA S ∧ ClassB S) := by
  refine ⟨?_, fun ⟨⟨⟨a, ha⟩, _⟩, hb, _⟩ => ha (hb a)⟩
  by_cases hd : ∀ a : Fin 6, (a, a) ∈ S
  · exact Or.inr ⟨hd, ht, hn⟩
  · exact Or.inl ⟨by simpa only [not_forall] using hd, ht, hn⟩

end Erdos811.Census
