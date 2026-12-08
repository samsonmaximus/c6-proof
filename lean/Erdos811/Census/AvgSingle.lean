/-
A single support of class (b) excluded for `𝒢`-averaging families by six averaging instances
(paper Theorem 6.2), from one run of `checkAvgClass` (`Erdos811/Census/AvgCheck.lean`).

The files of record carry order hypotheses `D(i,i) ≥ D(j,j)` for transpositions `(i j)` of the
colours that map the support to itself (paper §5.7); the region they exclude is
`orderRegion S P`.  `ExcludedFor.orderRegion_drop` removes one hypothesis by mapping the tables
with `D(i,i) < D(j,j)` by the transposition (paper Lemma 4.5; Lemma 6.1 for the averaging
property, through `RenameStable`), so the six files exclude all of `𝒟(S)`
(`excludedFor_of_checkAvgClass`).  This generalises REF_50's `no_record_c10125_full`.
-/
import Erdos811.Census.AvgCheck
import Erdos811.Census.Excluded
import Erdos811.Engine.Avg

open MeasureTheory

namespace Erdos811.Census

open Erdos811.Engine

theorem mem_cellsOfMask {m : Nat} {s : Cell} : s ∈ cellsOfMask m ↔ s ∈ maskSet m := by
  obtain ⟨a, b⟩ := s
  simp only [cellsOfMask, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
    mem_maskSet, idx]
  constructor
  · rintro ⟨a', b', h⟩
    by_cases hb : m.testBit (6 * a'.val + b'.val) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hb
    · simp [hb] at h
  · intro h
    exact ⟨a, b, by simp [h]⟩

theorem swapC_eq (i j : Col) : swapC i j = Equiv.swap i j := by
  funext x; rw [Equiv.swap_apply_def]; rfl

/-- The order region `𝓡(S, H)` of the hypotheses `D(j,j) ≤ D(i,i)`, `(i, j) ∈ P` (paper
Definition 4.6, a region). -/
def orderRegion (S : Finset Cell) (P : List (Col × Col)) : Set Table :=
  {D | tsupp D = S ∧ ∀ p ∈ P, D p.2 p.2 ≤ D p.1 p.1}

theorem orderRegion_nil (S : Finset Cell) : orderRegion S [] = suppTables S := by
  ext D; simp [orderRegion, suppTables]

/-- The transposition `(i j)` maps the support of mask `m` to itself, if `diagPairsOk` says so. -/
theorem gimg_swap_of_ok {m : Nat} {i j : Col} {P : List (Col × Col)}
    (hok : diagPairsOk m ((i, j) :: P) = true) :
    gimg (Equiv.swap i j, false) (maskSet m) = maskSet m := by
  simp only [diagPairsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨-, hfix⟩, -⟩, -⟩ := hok
  ext s
  rw [mem_gimg, mem_maskSet, mem_maskSet]
  simp only [act, ginv, Bool.false_eq_true, ↓reduceIte, Equiv.swap_inv, idx]
  rw [hfix s.1 s.2, swapC_eq]

/-- One order hypothesis can be dropped (paper §5.7 with Lemma 4.5). -/
theorem ExcludedFor.orderRegion_drop {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢) {m : Nat}
    {i j : Col} {P : List (Col × Col)} (hok : diagPairsOk m ((i, j) :: P) = true)
    (h : ExcludedFor 𝒢 (orderRegion (maskSet m) ((i, j) :: P))) :
    ExcludedFor 𝒢 (orderRegion (maskSet m) P) := by
  have hγ := gimg_swap_of_ok hok
  simp only [diagPairsOk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨-, -⟩, hdis⟩, -⟩ := hok
  intro Ω _ μ _ J u v hadm havg ⟨hS, hP⟩
  by_cases hij : table μ u v j j ≤ table μ u v i i
  · refine h Ω μ J u v hadm havg ⟨hS, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]; exact hij
    · exact hP p hp
  · let γ : Gam := (Equiv.swap i j, false)
    refine h Ω μ _ _ _ (hadm.act γ) (averaging_perm h𝒢 γ.1 havg) ⟨?_, ?_⟩
    · exact (supp_actPair (μ := μ) γ u v).trans (by rw [show supp μ u v = maskSet m from hS, hγ])
    · have ht : ∀ a b, table μ (actPair γ u v).1 (actPair γ u v).2 a b
          = table μ u v (Equiv.swap i j a) (Equiv.swap i j b) := by
        intro a b
        simp only [actPair, γ, Bool.false_eq_true, ↓reduceIte]
        rw [table_perm', Equiv.symm_swap]
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]
        simp only [ht, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact le_of_lt (not_le.mp hij)
      · have hq := hdis p hp
        have h1 := hq.1.1.1
        have h2 := hq.1.1.2
        have h3 := hq.1.2
        have h4 := hq.2
        simp only [ht, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        exact hP p hp

theorem ExcludedFor.orderRegion_nil {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢) {m : Nat} :
    ∀ {P : List (Col × Col)}, diagPairsOk m P = true →
      ExcludedFor 𝒢 (orderRegion (maskSet m) P) → ExcludedFor 𝒢 (orderRegion (maskSet m) [])
  | [], _, h => h
  | (i, j) :: P, hok, h => by
    have hP : diagPairsOk m P = true := by
      simp only [diagPairsOk, Bool.and_eq_true] at hok; exact hok.2
    exact ExcludedFor.orderRegion_nil h𝒢 hP (h.orderRegion_drop h𝒢 hok)

/-- **A single support excluded by averaging certificates** (paper Theorem 6.2 for one support,
with the order of §5.7): if `checkAvgClass` accepts the six files of the support `m` with order
hypotheses `P`, functional `g` and `κ = kn/kd`, at a coverage depth `d ≤ 6`, then `𝒟(S)`,
`S = maskSet m`, is excluded for `𝒢`-averaging families, for every `𝒢` closed under renaming that
contains `(2, g, kn/kd)`. -/
theorem excludedFor_of_checkAvgClass {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢)
    {jsons lrats : Col → String} {m : Nat} {P : List (Col × Col)} {σ : Col × Col}
    {g : Col → Col → Col → Int} {kn kd c : Int} {R C : List Int} {d : ℕ} (hd : d ≤ 6)
    (h : checkAvgClass jsons lrats m P σ g kn kd c R C d = true)
    (hG : (⟨2, g2 g, (kn : ℚ) / kd⟩ : AvgTriple) ∈ 𝒢) :
    ExcludedFor 𝒢 (suppTables (maskSet m)) := by
  simp only [checkAvgClass, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  obtain ⟨hall, hok⟩ := h
  rw [← orderRegion_nil]
  refine ExcludedFor.orderRegion_nil h𝒢 hok ?_
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ havg ⟨hS, hP⟩
  refine no_record_of_checkCertAvg hall μ J hbal hrf (hcov.mono hd) 𝒢 havg hG u v hrec ?_ ?_
  · intro a b
    rw [mem_cellsOfMask, ← hS, mem_tsupp]
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    have := hP p hp
    simp only [TableHyp.Holds, diagHyp, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    linarith

/-! ### Regions with thresholds: the maximal image in the stabiliser -/

/-- The region `{D ∈ 𝒟(S) : k_t Σ_a D(a,a) ≥ κ_t λ for t ∈ T}` (the scheme `S(θ)`, paper §6.3). -/
def thrRegion (S : Finset Cell) (T : List (Int × Int)) : Set Table :=
  {D | tsupp D = S ∧ ∀ t ∈ T, (t.2 : ℝ) / 6 ≤ (t.1 : ℝ) * ∑ a, D a a}

theorem thrRegion_nil (S : Finset Cell) : thrRegion S [] = suppTables S := by
  ext D; simp [thrRegion, suppTables]

theorem sum_swap_sub (w E : Fin 6 → ℝ) {i j : Fin 6} (hij : i ≠ j) :
    ∑ a, w a * (E (Equiv.swap i j a) - E a) = (w i - w j) * (E j - E i) := by
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun a _ ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    rw [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, sub_self, mul_zero]]
  rw [Finset.sum_pair hij, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem gimg_swap_of_swapFixes {m : Nat} {i j : Col} (h : swapFixes m i j = true) :
    gimg (Equiv.swap i j, false) (maskSet m) = maskSet m := by
  simp only [swapFixes, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  ext s
  rw [mem_gimg, mem_maskSet, mem_maskSet]
  simp only [act, ginv, Bool.false_eq_true, ↓reduceIte, Equiv.swap_inv, idx]
  rw [h s.1 s.2, swapC_eq]

theorem finRange_six : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide

/-- **A region `t ≥ θλ` or `t ≤ θλ` of a single support excluded by averaging certificates**
(paper Theorem 6.2; scheme `S(θ)`, §6.3): if `checkAvgRegion` accepts the six files of the support
`m` with order hypotheses `P` (acyclic by the weights `w`, transpositions in the stabiliser) and
thresholds `T`, then `thrRegion (maskSet m) T` is excluded for `𝒢`-averaging families, for every
`𝒢` closed under renaming that contains `(2, g, kn/kd)`.  Proof: among the images `πD`, `π` in the
stabiliser of `S`, take one maximizing `Σ_a w_a (πD)(a,a)`; it satisfies the order hypotheses
(else the transposition of a violated pair would increase the sum) and the thresholds (`t` is
invariant). -/
theorem excludedFor_of_checkAvgRegion {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢)
    {jsons lrats : Col → String} {m : Nat} {P : List (Col × Col)} {T : List (Int × Int)}
    {w : List Int} {σ : Col × Col} {g : Col → Col → Col → Int} {kn kd c : Int} {R C : List Int}
    {d : ℕ} (hd : d ≤ 6) (h : checkAvgRegion jsons lrats m P T w σ g kn kd c R C d = true)
    (hG : (⟨2, g2 g, (kn : ℚ) / kd⟩ : AvgTriple) ∈ 𝒢) :
    ExcludedFor 𝒢 (thrRegion (maskSet m) T) := by
  classical
  simp only [checkAvgRegion, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  obtain ⟨hall, hok⟩ := h
  simp only [orderOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  intro Ω _ μ _ J u v hadm havg ⟨hS, hT⟩
  let S := maskSet m
  let G : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter fun π => gimg (π, false) S = S
  let W : Fin 6 → ℝ := fun a => (w.getD a.val 0 : ℝ)
  let f : Equiv.Perm (Fin 6) → ℝ := fun π => ∑ a, W a * table μ (π ∘ u) (π ∘ v) a a
  have h1 : (1 : Equiv.Perm (Fin 6)) ∈ G := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    ext s; rw [mem_gimg]; simp [act, ginv]
  obtain ⟨π, hπ, hmax⟩ := G.exists_max_image f ⟨1, h1⟩
  have hπS : gimg (π, false) S = S := (Finset.mem_filter.mp hπ).2
  let γ : Gam := (π, false)
  have hu' : (actPair γ u v).1 = π ∘ u := rfl
  have hv' : (actPair γ u v).2 = π ∘ v := rfl
  have hsupp : supp μ (π ∘ u) (π ∘ v) = S := by
    rw [← hu', ← hv', supp_actPair, show supp μ u v = S from hS, hπS]
  refine no_record_of_checkCertAvg hall μ _ (hadm.act γ).2.1 (hadm.act γ).2.2.1
    ((hadm.act γ).2.2.2.1.mono hd) 𝒢 (averaging_perm h𝒢 π havg) hG (π ∘ u) (π ∘ v)
    (hadm.act γ).2.2.2.2 ?_ ?_
  · intro a b
    rw [mem_cellsOfMask, show maskSet m = S from rfl, ← hsupp, mem_supp]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · -- an order hypothesis: maximality of `π`
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hfix, hw⟩ := hok p hp
      have hij : p.1 ≠ p.2 := fun e => by rw [e] at hw; exact lt_irrefl _ hw
      have hσG : Equiv.swap p.1 p.2 * π ∈ G := by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        have := gimg_gmul (Equiv.swap p.1 p.2, false) (π, false) S
        simp only [gmul, Bool.xor_false] at this
        rw [this, hπS]
        exact gimg_swap_of_swapFixes hfix
      have hle := hmax _ hσG
      let E : Fin 6 → ℝ := fun a => table μ (π ∘ u) (π ∘ v) a a
      have hf : f (Equiv.swap p.1 p.2 * π) = ∑ a, W a * E (Equiv.swap p.1 p.2 a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Equiv.Perm.coe_mul, E]
        rw [Function.comp_assoc, Function.comp_assoc, table_perm', Equiv.symm_swap]
      have hdiff := sum_swap_sub W E hij
      have hWij : W p.2 < W p.1 := by simp only [W]; exact_mod_cast hw
      have : E p.2 ≤ E p.1 := by
        have h2 : ∑ a, W a * (E (Equiv.swap p.1 p.2 a) - E a) ≤ 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [← hf]
          exact sub_nonpos.mpr hle
        rw [hdiff] at h2
        nlinarith
      simp only [TableHyp.Holds, diagHyp, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      push_cast
      simp only [E] at this
      linarith
    · -- a threshold: `t` is invariant
      obtain ⟨t, htT, rfl⟩ := List.mem_map.mp ht
      have hsum : ∑ a, table μ (π ∘ u) (π ∘ v) a a = ∑ a, table μ u v a a := by
        simp only [table_perm']
        exact Equiv.sum_comp π.symm (fun a => table μ u v a a)
      have := hT t htT
      simp only [TableHyp.Holds, thrHyp, finRange_six, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      rw [← hsum] at this
      simp only [Fin.sum_univ_six] at this
      push_cast
      linarith

/-- The two regions `k t ≥ κ λ` and `-k t ≥ -κ λ` cover `𝒟(S)` (the scheme `S(θ)`: "the same `θ` is
used on both sides, so the two regions cover all tables"). -/
theorem ExcludedFor.of_thr_split {𝒢 : Set AvgTriple} {S : Finset Cell} {k κ : Int}
    (hhi : ExcludedFor 𝒢 (thrRegion S [(k, κ)])) (hlo : ExcludedFor 𝒢 (thrRegion S [(-k, -κ)])) :
    ExcludedFor 𝒢 (suppTables S) := by
  intro Ω _ μ _ J u v hadm havg hS
  rcases le_total ((κ : ℝ) / 6) ((k : ℝ) * ∑ a, table μ u v a a) with h | h
  · exact hhi Ω μ J u v hadm havg ⟨hS, by simpa using h⟩
  · refine hlo Ω μ J u v hadm havg ⟨hS, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    push_cast
    linarith

end Erdos811.Census
