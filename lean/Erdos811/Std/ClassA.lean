/-
Class (a) from the standard-instance batches (lane L-LEAN-STD): the assembly of
`ClassAExcluded` from the completeness statement of lane L-LEAN-QA (`classA_complete` of
`lean_qa/Erdos811/QA/Complete.lean`, taken here as the hypothesis `hcomp`, with the same lists
`cubesA`, `listedA`, `nfRecords`, `namedQD`, `namedQR`: `Erdos811/QA/Defs.lean`, a copy checked by
`scripts/std_check_qa_copies.sh`), the batches (any list `bs` of batches whose theorems are given,
`SoundBatches bs`), three tests on concrete data, and the exclusions of the 54 named supports
(hypotheses `hQD`, `hQR`).

* records: `recsCheck bs` — every record of lean_qa's record string with tag `< 5` has its image
  matched by a cube of a batch (`excluded_nfRecords`);
* forcing cubes: `cubesCheck bs` — every cube of `cubesA` is contained in a cube of a batch
  (`excluded_cubesA`);
* listed supports: `listedCheck bs` — every listed support `m` is mapped by a group element of the
  data (`listedData`) to an image matched by a cube of a batch (`excluded_listedA`).

Then `classAExcluded_of_complete`: the five cases of `hcomp`, `Excluded.gimg` back along `g`.
-/
import Erdos811.Std.Sound
import Erdos811.QA.Defs

open MeasureTheory

namespace Erdos811.Std

open Erdos811.Engine Erdos811.Census Erdos811.QA

/-- A list of batches `(coverage depth, cubes)` whose batch theorems hold. -/
def SoundBatches (bs : List (ℕ × List (ℕ × ℕ))) : Prop :=
  ∀ b ∈ bs, b.1 ≤ 6 ∧ CubeBatchExcludes b.1 (cubesOf b.2)

theorem Excluded.mono {R R' : Set Table} (h : R ⊆ R') (h' : Excluded R') : Excluded R :=
  fun Ω _ μ _ J u v hadm hR => h' Ω μ J u v hadm (h hR)

theorem suppTables_subset_cubeTables {S : Finset Cell} {c : CubeRec} (h : Matches S c) :
    suppTables S ⊆ cubeTables c := by
  intro D hD
  have hD' : tsupp D = S := hD
  show Matches (tsupp D) c
  rw [hD']
  exact h

theorem excluded_of_coveredImg {bs : List (ℕ × List (ℕ × ℕ))} (hbs : SoundBatches bs) {img : ℕ}
    (h : coveredImg (bs.map Prod.snd) img = true) : Excluded (suppTables (maskSet img)) := by
  simp only [coveredImg, List.any_eq_true, List.mem_map] at h
  obtain ⟨_, ⟨b, hb, rfl⟩, p, hp, hm⟩ := h
  exact excluded_supp_of_batch (hbs b hb).1 (hbs b hb).2 hp (matches_of_matchesMask hm 0)

theorem testBit_of_land {a b i : ℕ} (h : a &&& b = b) (hb : b.testBit i = true) :
    a.testBit i = true := by
  have := congrArg (fun m => m.testBit i) h
  simp only [Nat.testBit_land, hb, Bool.and_true] at this
  exact this

/-- A cube record contained in a cube of a batch is excluded. -/
theorem excluded_of_coveredCube {bs : List (ℕ × List (ℕ × ℕ))} (hbs : SoundBatches bs)
    {c : CubeRec} (h : coveredCube (bs.map Prod.snd) c.pos c.neg = true) :
    Excluded (cubeTables c) := by
  simp only [coveredCube, List.any_eq_true, List.mem_map] at h
  obtain ⟨_, ⟨b, hb, rfl⟩, p, hp, hs⟩ := h
  simp only [subCube, Bool.and_eq_true, beq_iff_eq] at hs
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ hT
  have hT' : Matches (supp μ u v) c := hT
  refine (hbs b hb).2 Ω μ J hbal hrf (hcov.mono (hbs b hb).1) u v hrec (cubeOfMasks p.1 p.2)
    (List.mem_map.mpr ⟨p, hp, rfl⟩) (fun s hs' => ?_) (fun s hs' => ?_)
  · rw [← mem_supp (μ := μ)]
    refine hT'.1 ?_
    rw [mem_maskSet]
    exact testBit_of_land hs.1 (mem_maskSet.mp (mem_cubeOfMasks_fst.mp hs'))
  · have hns : s ∉ supp μ u v := by
      refine Finset.disjoint_left.mp hT'.2 ?_
      rw [mem_maskSet]
      exact testBit_of_land hs.2 (mem_maskSet.mp (mem_cubeOfMasks_snd.mp hs'))
    rw [mem_supp, not_lt] at hns
    exact le_antisymm hns (table_nonneg _ _)

/-! ### The records of the non-forcing part -/

/-- Every record of the table `T` (tag `< 5`) of lean_qa's record string is matched by a cube of
a batch. -/
def recsCheckTab (bs : List (ℕ × List (ℕ × ℕ))) (T : Tab) : Bool :=
  (allRecs recData).all fun r => decide (5 ≤ r.tag) || decide (tabOf r.tag ≠ T)
    || coveredImg (bs.map Prod.snd) r.img

/-- Every record with tag `< 5` is matched by a cube of a batch. -/
def recsCheck (bs : List (ℕ × List (ℕ × ℕ))) : Bool :=
  (allRecs recData).all fun r => decide (5 ≤ r.tag) || coveredImg (bs.map Prod.snd) r.img

theorem excluded_nfRecords_tab {bs : List (ℕ × List (ℕ × ℕ))} (hbs : SoundBatches bs) {T : Tab}
    (h : recsCheckTab bs T = true) : ∀ r ∈ nfRecords, r.1 = T → Excluded (suppTables r.2) := by
  intro r hr hT
  simp only [nfRecords, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨x, ⟨hx, htag⟩, rfl⟩ := hr
  simp only [recsCheckTab, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h x hx with (h1 | h1) | h1
  · omega
  · exact absurd hT h1
  · exact excluded_of_coveredImg hbs h1

/-- **The standard images of record are excluded** (paper Theorem 5.11 for the batches). -/
theorem excluded_nfRecords {bs : List (ℕ × List (ℕ × ℕ))} (hbs : SoundBatches bs)
    (h : recsCheck bs = true) : ∀ r ∈ nfRecords, Excluded (suppTables r.2) := by
  intro r hr
  simp only [nfRecords, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨x, ⟨hx, htag⟩, rfl⟩ := hr
  simp only [recsCheck, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h x hx with h1 | h1
  · omega
  · exact excluded_of_coveredImg hbs h1

/-! ### The forcing cubes -/

/-- Every cube of `cubesA` lies in a cube of a batch. -/
def cubesCheck (bs : List (ℕ × List (ℕ × ℕ))) : Bool :=
  cubesA.all fun c => coveredCube (bs.map Prod.snd) c.cube.pos c.cube.neg

theorem excluded_cubesA {bs : List (ℕ × List (ℕ × ℕ))} (hbs : SoundBatches bs)
    (h : cubesCheck bs = true) : ∀ c ∈ cubesA, Excluded (cubeTables c.cube) := by
  intro c hc
  simp only [cubesCheck, List.all_eq_true] at h
  exact excluded_of_coveredCube hbs (h c hc)

/-! ### The listed supports -/

/-- A listed support `m` with a group element `(permOfList p, sw)` and the image `img`. -/
structure ListedG where
  m : ℕ
  p : List ℕ
  sw : Bool
  img : ℕ

/-- The data `m p₀ … p₅ sw img` (`lean/data/std/listed_gam.txt`, written by
`scripts/std_listed.py`; untrusted). -/
def listedData : List ListedG :=
  (parseNatRows (include_str "../../data/std/listed_gam.txt")).filterMap fun r =>
    match r with
    | [m, p0, p1, p2, p3, p4, p5, sw, img] => some ⟨m, [p0, p1, p2, p3, p4, p5], sw == 1, img⟩
    | _ => none

/-- Every listed support is mapped by a group element of the data to an image matched by a cube of
a batch. -/
def listedCheck (bs : List (ℕ × List (ℕ × ℕ))) : Bool :=
  listedN.all fun m => listedData.any fun x => x.m == m
    && decide (gimg (permOfList x.p, x.sw) (maskSet x.m) = maskSet x.img)
    && coveredImg (bs.map Prod.snd) x.img

theorem excluded_listedA {bs : List (ℕ × List (ℕ × ℕ))} (hbs : SoundBatches bs)
    (h : listedCheck bs = true) : ∀ S ∈ listedA, Excluded (suppTables S) := by
  intro S hS
  simp only [listedA, List.mem_map] at hS
  obtain ⟨m, hm, rfl⟩ := hS
  simp only [listedCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨x, -, ⟨⟨rfl, himg⟩, hcov⟩⟩ := h m hm
  have h1 := (excluded_of_coveredImg hbs hcov).gimg (ginv (permOfList x.p, x.sw))
  rwa [← himg, gimg_ginv_gimg] at h1

/-! ### Assembly -/

/-- **`ClassAExcluded` from the completeness of class (a)** (the statement of lean_qa's
`classA_complete` is the hypothesis `hcomp`), the batches and the three tests, and the
exclusions of the named supports.  For any family `𝒢` (no averaging is used). -/
theorem classAExcluded_of_complete {bs : List (ℕ × List (ℕ × ℕ))} (hbs : SoundBatches bs)
    (hrec : recsCheck bs = true) (hcub : cubesCheck bs = true) (hlist : listedCheck bs = true)
    (hQD : ∀ S ∈ namedQD, Excluded (suppTables S)) (hQR : ∀ S ∈ namedQR, Excluded (suppTables S))
    (hcomp : ∀ S : Finset Cell, ClassA S →
      (Forcing S ∧ ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA) ∨
      (¬ Forcing S ∧ ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨
        gimg g S ∈ namedQR))
    (𝒢 : Set AvgTriple) : ClassAExcluded 𝒢 := by
  intro S hS
  apply Excluded.excludedFor
  have key : ∀ g : Gam, Excluded (suppTables (gimg g S)) → Excluded (suppTables S) := by
    intro g h
    have := h.gimg (ginv g)
    rwa [gimg_ginv_gimg] at this
  rcases hcomp S hS with ⟨-, g, ⟨c, hc, hm⟩ | hl⟩ | ⟨-, g, ⟨r, hr, he⟩ | hd | hq⟩
  · exact key g (Excluded.mono (suppTables_subset_cubeTables hm) (excluded_cubesA hbs hcub c hc))
  · exact key g (excluded_listedA hbs hlist _ hl)
  · exact key g (by rw [he]; exact excluded_nfRecords hbs hrec r hr)
  · exact key g (hQD _ hd)
  · exact key g (hQR _ hq)

end Erdos811.Std
