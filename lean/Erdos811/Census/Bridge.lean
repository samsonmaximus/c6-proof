/-
Bridges between the census (`Erdos811/Census/`, merged from `lean_q/`) and the statements about
words (`Erdos811/Words.lean`, the certificate theorems), moved into the project from REF_50's
scratch files (`prover/lanes/REF_50/Check1.lean`, `Check2.lean`; item 4 of its list):

* `supp μ u v`, the support of the table `D_uv` as a finset of cells, and `tsupp D` for any table;
* `actPair γ u v`, the action of `Γ` on ordered pairs (paper §4.2), and
  `supp_actPair : supp (γ(u,v)) = gimg γ (supp u v)` (paper Lemma 4.5: "the table of `γ(u,v)` is
  `γ D_uv`");
* `totalSupport_supp`: the support of the table of two balanced words has total support
  (paper §4.2, Birkhoff's theorem, Mathlib's `exists_eq_sum_perm_of_mem_doublyStochastic`);
* `not_isSC_iff`: the non-sc clause of `ClassB` is `¬ IsSC`;
* `cubeAgrees` (a Boolean test) and `matches_iff`: `Matches` of a cube record on the support is
  the hypothesis pair `hpos`/`hneg` of the cube theorems (`Erdos811/Engine/Final.lean`).
-/
import Erdos811.Census.Gen
import Erdos811.Sym
import Erdos811.Engine.Defs
import Mathlib.Analysis.Convex.Birkhoff

open MeasureTheory

namespace Erdos811.Census

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A `6 × 6` table (paper §4.2: an element of `𝒟` when it is the table of two balanced words). -/
abbrev Table := Fin 6 → Fin 6 → ℝ

/-- The support of a table: its positive cells. -/
noncomputable def tsupp (D : Table) : Finset Cell := by
  classical exact Finset.univ.filter fun s => 0 < D s.1 s.2

theorem mem_tsupp {D : Table} {s : Cell} : s ∈ tsupp D ↔ 0 < D s.1 s.2 := by
  classical simp [tsupp]

/-- The support of the table `D_uv` (paper §3.1). -/
noncomputable abbrev supp (μ : Measure Ω) (u v : Ω → Fin 6) : Finset Cell := tsupp (table μ u v)

theorem mem_supp {u v : Ω → Fin 6} {s : Cell} : s ∈ supp μ u v ↔ 0 < table μ u v s.1 s.2 :=
  mem_tsupp

/-- The diagonal clause of `ClassB` on a support. -/
theorem diag_mem_supp_iff {u v : Ω → Fin 6} (a : Fin 6) :
    (a, a) ∈ supp μ u v ↔ 0 < table μ u v a a := mem_supp

/-! ### The action of `Γ` on ordered pairs of words -/

/-- Paper §4.2: "`(π,0)(u,v) = (π∘u, π∘v)` and `(π,1)(u,v) = (π∘v, π∘u)`". -/
def actPair (γ : Gam) (u v : Ω → Fin 6) : (Ω → Fin 6) × (Ω → Fin 6) :=
  if γ.2 then (γ.1 ∘ v, γ.1 ∘ u) else (γ.1 ∘ u, γ.1 ∘ v)

/-- Paper Lemma 4.5: "the table of `γ(u,v)` is `γ D_uv`", on supports. -/
theorem supp_actPair (γ : Gam) (u v : Ω → Fin 6) :
    supp μ (actPair γ u v).1 (actPair γ u v).2 = gimg γ (supp μ u v) := by
  ext s
  rw [mem_gimg, mem_supp, mem_supp]
  obtain ⟨π, e⟩ := γ
  cases e
  · simp only [actPair, Bool.false_eq_true, ↓reduceIte, act, ginv]
    rw [table_perm' π u v]
    rfl
  · simp only [actPair, ↓reduceIte, act, ginv]
    rw [table_perm' π v u, table_comm]
    rfl

/-! ### Total support (paper §4.2, Birkhoff) -/

theorem totalSupport_supp [IsFiniteMeasure μ] {u v : Ω → Fin 6} (hu : IsBalancedWord μ u)
    (hv : IsBalancedWord μ v) : TotalSupport (supp μ u v) := by
  classical
  let M : Matrix (Fin 6) (Fin 6) ℝ := fun a b => 6 * table μ u v a b
  have hM : M ∈ doublyStochastic ℝ (Fin 6) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => by simp only [M]; linarith [table_nonneg (μ := μ) (p := u) (q := v) i j],
      fun i => ?_, fun j => ?_⟩
    · simp only [M, ← Finset.mul_sum, sum_table_row_balanced hu hv]; norm_num
    · simp only [M, ← Finset.mul_sum, sum_table_col_balanced hu hv]; norm_num
  obtain ⟨w, hw0, -, hsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hP : ∀ (τ : Equiv.Perm (Fin 6)) (i j : Fin 6),
      τ.permMatrix ℝ i j = if τ i = j then 1 else 0 := by
    intro τ i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  have hMe : ∀ i j, M i j = ∑ τ, w τ * (if τ i = j then 1 else 0) := by
    intro i j
    rw [← hsum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hP]
  intro s hs
  have hpos : 0 < M s.1 s.2 := by
    rw [mem_supp] at hs
    simp only [M]; linarith
  rw [hMe] at hpos
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 6), 0 < w σ * (if σ s.1 = s.2 then 1 else 0) := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h0 := Finset.sum_nonpos (s := Finset.univ) fun τ (_ : τ ∈ Finset.univ) => hcon τ
    linarith
  have hσs : σ s.1 = s.2 := by
    by_contra h; simp [h] at hσ
  refine ⟨σ, hσs, fun i => ?_⟩
  have hge : w σ ≤ M i (σ i) := by
    rw [hMe]
    have := Finset.single_le_sum (f := fun τ => w τ * (if τ i = σ i then (1 : ℝ) else 0))
      (fun τ _ => mul_nonneg (hw0 τ) (by split_ifs <;> norm_num)) (Finset.mem_univ σ)
    simpa using this
  have hwσ : 0 < w σ := by simpa [hσs] using hσ
  rw [mem_supp]
  simp only [M] at hge
  show 0 < table μ u v i (σ i)
  linarith

/-! ### Split-compatibility against the 20 masks -/

theorem not_isSC_iff {u v : Ω → Fin 6} :
    ¬ IsSC μ u v ↔ ∀ k : Fin 20, ¬ supp μ u v ⊆ scMask k := by
  classical
  rw [isSC_iff_mask]
  constructor
  · intro h k hk
    refine h ⟨k, k.isLt, fun a b hab => ?_⟩
    have := hk (show (a, b) ∈ supp μ u v from mem_supp.mpr hab)
    simpa [scMask] using this
  · rintro h ⟨m, hm, hm'⟩
    refine h ⟨m, hm⟩ fun s hs => ?_
    rw [mem_supp] at hs
    simpa [scMask] using hm' s.1 s.2 hs

/-- The support of a pair of record of a family of balanced words with full diagonal is of
class (b). -/
theorem classB_supp [IsFiniteMeasure μ] {u v : Ω → Fin 6} (hu : IsBalancedWord μ u)
    (hv : IsBalancedWord μ v) (hsc : ¬ IsSC μ u v) (hd : ∀ a : Fin 6, (a, a) ∈ supp μ u v) :
    ClassB (supp μ u v) :=
  ⟨hd, totalSupport_supp hu hv, not_isSC_iff.mp hsc⟩

/-! ### Cube records against the cubes of the engine -/

open Erdos811.Engine in
/-- The record `c` (bit masks `pos`, `neg`, bit `6a + b` for the cell `(a, b)`) has the cells
`cb.1` present and `cb.2` absent: a Boolean test on concrete data. -/
def cubeAgrees (c : CubeRec) (cb : Cube) : Bool :=
  allCells.all fun s => (c.pos.testBit (idx s) == cb.1.contains s) &&
    (c.neg.testBit (idx s) == cb.2.contains s)

open Erdos811.Engine in
theorem maskSet_of_cubeAgrees {c : CubeRec} {cb : Cube} (h : cubeAgrees c cb = true) :
    maskSet c.pos = cb.1.toFinset ∧ maskSet c.neg = cb.2.toFinset := by
  simp only [cubeAgrees, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨Finset.ext fun s => ?_, Finset.ext fun s => ?_⟩
  · rw [mem_maskSet, (h s (mem_allCells s)).1, List.mem_toFinset, List.contains_iff_mem]
  · rw [mem_maskSet, (h s (mem_allCells s)).2, List.mem_toFinset, List.contains_iff_mem]

open Erdos811.Engine in
/-- `Matches` of `lean_q` for the support is the hypothesis pair of the cube theorems. -/
theorem matches_iff {u v : Ω → Fin 6} {c : CubeRec} {cb : Cube} (h : cubeAgrees c cb = true) :
    Matches (supp μ u v) c ↔
      ((∀ s ∈ cb.1, 0 < table μ u v s.1 s.2) ∧ (∀ s ∈ cb.2, table μ u v s.1 s.2 = 0)) := by
  classical
  obtain ⟨hp, hn⟩ := maskSet_of_cubeAgrees h
  unfold Matches
  rw [hp, hn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => mem_supp.mp (h1 (List.mem_toFinset.mpr hs)), fun s hs => ?_⟩
    have hns : s ∉ supp μ u v := Finset.disjoint_left.mp h2 (List.mem_toFinset.mpr hs)
    rw [mem_supp, not_lt] at hns
    exact le_antisymm hns (table_nonneg _ _)
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => mem_supp.mpr (h1 s (List.mem_toFinset.mp hs)),
      Finset.disjoint_left.mpr fun s hs hs' => ?_⟩
    rw [mem_supp, h2 s (List.mem_toFinset.mp hs)] at hs'
    exact lt_irrefl _ hs'

end Erdos811.Census
