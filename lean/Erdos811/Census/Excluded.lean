/-
Admissible triples and excluded sets of tables (paper Definition 4.6), the three propositions
that the assembly `Erdos811/Census/Assembly.lean` takes as hypotheses (`ClassBCubesExcluded`,
`ClassBSinglesExcluded`, `ClassAExcluded`), and the lemmas that transport an exclusion along `Γ`
(paper Lemma 4.5) or combine a cover by regions.  See `Assembly.lean` for how the propositions
are used and meant to be discharged.
-/
import Erdos811.Census.Bridge
import Erdos811.Census.Batch

open MeasureTheory

namespace Erdos811.Census

open Erdos811.Engine

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Admissible triples and excluded sets of tables (paper Definition 4.6) -/

/-- Paper Definition 4.6: "A triple `(J,u,v)` is *admissible* if `J` is a finite, rainbow-free,
`6`-covering family of balanced words on a probability space and `(u,v)` is a pair of record of
`J`."  (The probability measure is an instance argument of `Excluded`, `ExcludedFor`.) -/
def Admissible (μ : Measure Ω) (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6) : Prop :=
  J.Finite ∧ (∀ w ∈ J, IsBalancedWord μ w) ∧ RainbowFree μ J ∧ Covering μ 6 J ∧ IsRecord μ J u v

/-- Paper Definition 4.6: "A set `𝓡 ⊆ 𝒟` of tables is *excluded* if no admissible triple has
`D_uv ∈ 𝓡`."  A set of tables is a set of functions `Fin 6 → Fin 6 → ℝ`; only tables of balanced
words, which lie in `𝒟`, are ever tested. -/
def Excluded (R : Set Table) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6), Admissible μ J u v → table μ u v ∉ R

/-- Excluded *for `𝒢`-averaging families* (paper Theorem 6.2: "excluded for `𝒢*`-averaging
families by the averaging argument"): no admissible triple whose family is `𝒢`-averaging has
`D_uv ∈ 𝓡`. -/
def ExcludedFor (𝒢 : Set AvgTriple) (R : Set Table) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6), Admissible μ J u v → Averaging μ 𝒢 J →
      table μ u v ∉ R

theorem Excluded.excludedFor {R : Set Table} (h : Excluded R) (𝒢 : Set AvgTriple) :
    ExcludedFor 𝒢 R :=
  fun Ω _ μ _ J u v hadm _ => h Ω μ J u v hadm

/-- The tables matching a cube record (paper §5.4: "the sets of tables matching one of the
certified cubes"): all cells of `pos` present, no cell of `neg` present. -/
def cubeTables (c : CubeRec) : Set Table := {D | Matches (tsupp D) c}

/-- `𝒟(S)`: the tables with support exactly `S` (paper §4.2). -/
def suppTables (S : Finset Cell) : Set Table := {D | tsupp D = S}

/-! ### The three propositions -/

/-- **The class (b) cubes are excluded** (paper Theorem 5.10 for the certified batches of lane
L-QC; Proposition 7.1: "the sets of tables matching […] one of the certified cubes of class
(b)").  For every one of the 7,129 cube records of `certifiedCubes` (the records that
`classB_complete` uses), the set of tables matching it is excluded (Definition 4.6).

Each batch theorem `no_record_cube…` of depth `d ≤ 6` gives `CubeBatchExcludes d cubes`, and
`cubeExcluded_of_batch` turns it into `Excluded (cubeTables c)` for every record `c` that agrees
with a cube of the batch (`cubeAgrees c cb = true`, a test on concrete data). -/
def ClassBCubesExcluded : Prop :=
  ∀ c ∈ certifiedCubes, Excluded (cubeTables c)

/-- **The class (b) single supports are excluded** (paper §7, "Single supports, for every
covering family" and "Single supports, for averaging families"; Theorems 5.3 and 6.2;
Proposition 7.1: "the regions of the covers of the […] 82 single supports and of the 352 classes
treated by the scheme `S(θ)`").
* each of the 82 supports of `singlesFinite` is excluded (for every admissible triple);
* each of the 352 supports of `singlesSample` is excluded for `𝒢`-averaging families.
The two lists are kept apart as in `classB_complete`.  For `𝒢 = Gstar avgBase` this is what the
averaging certificates of record prove (Theorem 6.2, with `averaging_image` for the renamed
functionals). -/
def ClassBSinglesExcluded (𝒢 : Set AvgTriple) : Prop :=
  (∀ S ∈ singlesFinite, Excluded (suppTables S)) ∧
    (∀ S ∈ singlesSample, ExcludedFor 𝒢 (suppTables S))

/-- Class (a) (paper §7): a support with total support, contained in none of the 20 masks
(non-sc), with some diagonal cell absent. -/
def ClassA (S : Finset Cell) : Prop :=
  (∃ a : Fin 6, (a, a) ∉ S) ∧ TotalSupport S ∧ ∀ k : Fin 20, ¬ S ⊆ scMask k

/-- **Class (a) is excluded** (paper §7.1 and the class (a) part of Proposition 7.1: the 355
cubes of class (a), the 179 listed supports, the standard images (Theorem 5.11), the 54 single
supports).  For every support `S` of class (a), `𝒟(S)` is excluded for `𝒢`-averaging families.
The internal structure (a completeness statement up to `Γ` and the certificates) is left to the
lane that formalizes the class (a) exhaustion; `ExcludedFor.gimg` transports an exclusion from a
listed support to its `Γ`-images. -/
def ClassAExcluded (𝒢 : Set AvgTriple) : Prop :=
  ∀ S : Finset Cell, ClassA S → ExcludedFor 𝒢 (suppTables S)

/-! ### Lemma 4.5 for admissible triples -/

/-- The family `πJ` of paper §4.2. -/
abbrev permFam (π : Equiv.Perm (Fin 6)) (J : Set (Ω → Fin 6)) : Set (Ω → Fin 6) :=
  (fun w => π ∘ w) '' J

theorem isRecord_actPair {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6} (γ : Gam)
    (h : IsRecord μ J u v) :
    IsRecord μ (permFam γ.1 J) (actPair γ u v).1 (actPair γ u v).2 := by
  obtain ⟨π, e⟩ := γ
  cases e
  · exact isRecord_perm π h
  · exact isRecord_perm π (isRecord_swap h)

/-- Paper Lemma 4.5 for admissible triples: if `(J,u,v)` is admissible, so is `(πJ, γ(u,v))`,
`γ = (π, e)`. -/
theorem Admissible.act {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6} (h : Admissible μ J u v)
    (γ : Gam) : Admissible μ (permFam γ.1 J) (actPair γ u v).1 (actPair γ u v).2 := by
  obtain ⟨hfin, hbal, hrf, hcov, hrec⟩ := h
  exact ⟨hfin.image _, balanced_image γ.1 hbal, rainbowFree_perm γ.1 hrf, covering_perm γ.1 hcov,
    isRecord_actPair γ hrec⟩

theorem table_mem_suppTables {μ : Measure Ω} {u v : Ω → Fin 6} {S : Finset Cell} :
    table μ u v ∈ suppTables S ↔ supp μ u v = S := Iff.rfl

theorem table_mem_cubeTables {μ : Measure Ω} {u v : Ω → Fin 6} {c : CubeRec} :
    table μ u v ∈ cubeTables c ↔ Matches (supp μ u v) c := Iff.rfl

/-- `gimg (ginv γ) (gimg γ S) = S`. -/
theorem gimg_ginv_gimg (γ : Gam) (S : Finset Cell) : gimg (ginv γ) (gimg γ S) = S := by
  ext s; rw [mem_gimg, mem_gimg, ginv_ginv, act_ginv_act]

/-- Exclusion of `𝒟(S)` transports to `𝒟(γ S)` (paper §4.2: "if `𝓡` is excluded then `γ𝓡` is
excluded for every `γ ∈ Γ`"). -/
theorem Excluded.gimg {S : Finset Cell} (h : Excluded (suppTables S)) (γ : Gam) :
    Excluded (suppTables (gimg γ S)) := by
  intro Ω _ μ _ J u v hadm hS
  refine h Ω μ _ _ _ (hadm.act (ginv γ)) ?_
  rw [table_mem_suppTables, supp_actPair, table_mem_suppTables.mp hS, gimg_ginv_gimg]

/-- The same for `𝒢`-averaging families, `𝒢` closed under renaming. -/
theorem ExcludedFor.gimg {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢) {S : Finset Cell}
    (h : ExcludedFor 𝒢 (suppTables S)) (γ : Gam) : ExcludedFor 𝒢 (suppTables (gimg γ S)) := by
  intro Ω _ μ _ J u v hadm havg hS
  refine h Ω μ _ _ _ (hadm.act (ginv γ)) (averaging_perm h𝒢 _ havg) ?_
  rw [table_mem_suppTables, supp_actPair, table_mem_suppTables.mp hS, gimg_ginv_gimg]

/-- A set of tables covered by excluded sets is excluded (the use of a cover by regions). -/
theorem Excluded.of_cover {R : Set Table} {ι : Type*} {Rs : ι → Set Table}
    (hcov : R ⊆ ⋃ i, Rs i) (h : ∀ i, Excluded (Rs i)) : Excluded R := by
  intro Ω _ μ _ J u v hadm hR
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hR)
  exact h i Ω μ J u v hadm hi

theorem ExcludedFor.of_cover {𝒢 : Set AvgTriple} {R : Set Table} {ι : Type*}
    {Rs : ι → Set Table} (hcov : R ⊆ ⋃ i, Rs i) (h : ∀ i, ExcludedFor 𝒢 (Rs i)) :
    ExcludedFor 𝒢 R := by
  intro Ω _ μ _ J u v hadm havg hR
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hR)
  exact h i Ω μ J u v hadm havg hi

/-! ### From a batch theorem to `Excluded (cubeTables c)` -/

/-- A batch theorem of depth `d ≤ 6` excludes the tables of every cube record that agrees with
one of its cubes. -/
theorem cubeExcluded_of_batch {d : ℕ} {cubes : List Cube} (hd : d ≤ 6)
    (hB : CubeBatchExcludes d cubes) {c : CubeRec} {cb : Cube} (hcb : cb ∈ cubes)
    (hag : cubeAgrees c cb = true) : Excluded (cubeTables c) := by
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ hm
  obtain ⟨hpos, hneg⟩ := (matches_iff hag).mp (table_mem_cubeTables.mp hm)
  exact hB Ω μ J hbal hrf (hcov.mono hd) u v hrec cb hcb hpos hneg

end Erdos811.Census
