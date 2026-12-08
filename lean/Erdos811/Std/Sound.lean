/-
Soundness of the checkers of the standard instances (paper Theorem 5.11), lane L-LEAN-STD.

`checkStd3 a b c rule pool cubes lratz = true` gives `CubeBatchExcludes 2 (cubesOf cubes)` and
`checkStd4 … = true` gives `CubeBatchExcludes 3 (cubesOf cubes)`: no pair of record of a
rainbow-free, 2-covering (resp. 3-covering) family of balanced words on a probability space has a
table whose support matches one of the cubes.  Both are `Engine.no_record_of_checkBatch` for the
instances `inst3`, `inst4` (support free, no hypotheses, no mixed rows), whatever the descriptor
list (`rule = false` leaves out the clauses of the rule of record, paper Theorem 5.11 (i), but the
statement proved is the one with the rule: `IsRecord` is part of `Admissible`).

`excluded_supp_of_batch`, `excluded_cube_of_batch`: with depth `≤ 6`, every support matching a
cube of the batch, and every cube record with the masks of a cube of the batch, is excluded
(Definition 4.6).
-/
import Erdos811.Std.Check
import Erdos811.Census.Excluded

open MeasureTheory

namespace Erdos811.Std

open Erdos811.Engine Erdos811.Census

theorem cubeBatchExcludes_of_free {k d : ℕ} {I : Inst k} {ds : List (List (Lit k)) → List (Desc k)}
    {cuts : List (Cut k)} {cubes : List Cube} {lrat : String}
    (h : (instFree I && checkBatch I d ds cuts cubes lrat) = true) : CubeBatchExcludes d cubes := by
  intro Ω _ μ _ J hbal hrf hcov u v hrec cb hcb hpos hneg
  simp only [instFree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hS, hP⟩, hh⟩, hm⟩, hc⟩ := h
  exact no_record_of_checkBatch hc hS hP hh hm hbal hrf hcov hrec cb hcb hpos
    (fun s hs hlt => by rw [hneg s hs] at hlt; exact lt_irrefl _ hlt)

/-- **Theorem 5.11, three words**: a batch of cubes accepted by the checker of the three-word
standard instance of `(a, b; c)` is excluded for 2-covering families. -/
theorem batch3_of_check {a b c : Col} {rule : Bool} {pool lratz : String} {cubes : List (ℕ × ℕ)}
    (h : checkStd3 a b c rule pool cubes lratz = true) : CubeBatchExcludes 2 (cubesOf cubes) :=
  cubeBatchExcludes_of_free (by unfold checkStd3 at h; exact h)

/-- **Theorem 5.11, four words**: the same for the four-word standard instance of
`(a, b; c₁, c₂)` and 3-covering families. -/
theorem batch4_of_check {a b c1 c2 : Col} {rule : Bool} {pool lratz : String}
    {cubes : List (ℕ × ℕ)} (h : checkStd4 a b c1 c2 rule pool cubes lratz = true) :
    CubeBatchExcludes 3 (cubesOf cubes) :=
  cubeBatchExcludes_of_free (by unfold checkStd4 at h; exact h)

theorem mem_cellsAll (s : Col × Col) : s ∈ cellsAll := by
  obtain ⟨a, b⟩ := s
  simp [cellsAll]

theorem mem_cubeOfMasks_fst {p n : ℕ} {s : Col × Col} :
    s ∈ (cubeOfMasks p n).1 ↔ s ∈ maskSet p := by
  simp [cubeOfMasks, mem_cellsAll, mem_maskSet, idx]

theorem mem_cubeOfMasks_snd {p n : ℕ} {s : Col × Col} :
    s ∈ (cubeOfMasks p n).2 ↔ s ∈ maskSet n := by
  simp [cubeOfMasks, mem_cellsAll, mem_maskSet, idx]

/-- A batch of depth `≤ 6` excludes `𝒟(S)` for every support `S` that matches one of its cubes. -/
theorem excluded_supp_of_batch {d : ℕ} (hd : d ≤ 6) {L : List (ℕ × ℕ)}
    (hB : CubeBatchExcludes d (cubesOf L)) {p : ℕ × ℕ} (hp : p ∈ L) {S : Finset Cell}
    (hS : Matches S ⟨0, p.1, p.2⟩) : Excluded (suppTables S) := by
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ hT
  have hT' : supp μ u v = S := hT
  refine hB Ω μ J hbal hrf (hcov.mono hd) u v hrec (cubeOfMasks p.1 p.2)
    (List.mem_map.mpr ⟨p, hp, rfl⟩) (fun s hs => ?_) (fun s hs => ?_)
  · rw [← mem_supp (μ := μ), hT']
    exact hS.1 (mem_cubeOfMasks_fst.mp hs)
  · have hns : s ∉ supp μ u v := by
      rw [hT']
      exact Finset.disjoint_left.mp hS.2 (mem_cubeOfMasks_snd.mp hs)
    rw [mem_supp, not_lt] at hns
    exact le_antisymm hns (table_nonneg _ _)

/-- A batch of depth `≤ 6` excludes the tables of every cube record whose masks are those of one of
its cubes. -/
theorem excluded_cube_of_batch {d : ℕ} (hd : d ≤ 6) {L : List (ℕ × ℕ)}
    (hB : CubeBatchExcludes d (cubesOf L)) {p : ℕ × ℕ} (hp : p ∈ L) (c : CubeRec)
    (hc : c.pos = p.1 ∧ c.neg = p.2) : Excluded (cubeTables c) := by
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ hT
  have hT' : Matches (supp μ u v) c := hT
  refine hB Ω μ J hbal hrf (hcov.mono hd) u v hrec (cubeOfMasks p.1 p.2)
    (List.mem_map.mpr ⟨p, hp, rfl⟩) (fun s hs => ?_) (fun s hs => ?_)
  · rw [← mem_supp (μ := μ)]
    exact hT'.1 (by rw [hc.1]; exact mem_cubeOfMasks_fst.mp hs)
  · have hns : s ∉ supp μ u v :=
      Finset.disjoint_left.mp hT'.2 (by rw [hc.2]; exact mem_cubeOfMasks_snd.mp hs)
    rw [mem_supp, not_lt] at hns
    exact le_antisymm hns (table_nonneg _ _)

/-! ### Matching by masks -/

theorem matches_of_matchesMask {img : ℕ} {p : ℕ × ℕ} (h : matchesMask img p = true) (g : ℕ) :
    Matches (maskSet img) ⟨g, p.1, p.2⟩ := by
  simp only [matchesMask, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun s hs => ?_, Finset.disjoint_left.mpr fun s hs hs' => ?_⟩
  · rw [mem_maskSet] at hs ⊢
    have := congrArg (fun m => m.testBit (idx s)) h.1
    simp only [Nat.testBit_land, hs, Bool.and_true] at this
    exact this
  · rw [mem_maskSet] at hs hs'
    have := congrArg (fun m => m.testBit (idx s)) h.2
    simp [hs, hs'] at this

end Erdos811.Std
