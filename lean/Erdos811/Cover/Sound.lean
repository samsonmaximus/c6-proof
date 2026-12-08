/-
Covers by regions (paper §5.7, Proposition 7.1; lane L-SND `CLOSURES.md` §1.1 (COVER), §6.1–6.2),
soundness of the checker of `Erdos811/Cover/Check.lean`.

* `hReg S H`: the region `𝓡(S, H) = {D ∈ 𝒟(S) : D satisfies H}` (paper Definition 4.6, a region),
  for any list `H` of linear hypotheses `∑ c · D(a, b) ≥ κ λ` as in the certificate files.
* `excludedReg_of_checkDich`, `excludedReg_of_checkCertH`, `excludedForReg_of_checkCertAvg`: a
  region is excluded by a row-dichotomy pair (Proposition 5.6), by an instance without mixed rows
  (Theorem 5.3(ii)), or, for `𝒢`-averaging families, by six averaging instances (Theorem 6.2); the
  hypotheses of the files are exactly `H`.
* `exists_order`: the colours sorted by the diagonal of a table (an order of `perms6`).
* `cover_table`: if `coverOk m Ctx regs`, every table satisfying `Ctx` has an element `γ` of
  `stabList m` and a region `H ∈ regs` such that `D ∘ γ` satisfies `H`.
* `transport`, `Excluded.of_coverOk`, `ExcludedFor.of_coverOk` (**the cover lemma**): moreover
  `D ∘ γ` is the table of `γ⁻¹(u, v)` (Lemma 4.5) with the same support, so if every region of the
  cover is excluded, so is `𝓡(S, Ctx)`.
* `Excluded.split`, `ExcludedFor.split`: `𝓡(S, Ctx) = 𝓡(S, h₁ :: Ctx) ∪ 𝓡(S, h₂ :: Ctx)` for
  opposite hypotheses (`negOk`).
-/
import Erdos811.Cover.Check
import Erdos811.RowDich.Sound

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Cover

open Erdos811.Engine Erdos811.Census Erdos811.RowDich

/-- A hypothesis `∑ c · D(a, b) ≥ κ λ` holds for the table `D` (`λ = 1/6`). -/
def HoldsT (h : TableHyp) (D : Table) : Prop :=
  (h.2 : ℝ) / 6 ≤ (h.1.map fun e => (e.2 : ℝ) * D e.1.1 e.1.2).sum

/-- The region `𝓡(S, H)`: the tables with support `S` that satisfy the hypotheses `H`. -/
def hReg (S : Finset Cell) (H : List TableHyp) : Set Table :=
  {D | tsupp D = S ∧ ∀ h ∈ H, HoldsT h D}

theorem hReg_nil (S : Finset Cell) : hReg S [] = suppTables S := by
  ext D; simp [hReg, suppTables]

/-- The region `t`-thresholds `T` of the scheme `S(θ)` lies in the region of the threshold
hypotheses of the files. -/
theorem thrRegion_subset (S : Finset Cell) (T : List (Int × Int)) :
    thrRegion S T ⊆ hReg S (T.map thrHyp) := by
  rintro D ⟨hS, hT⟩
  refine ⟨hS, fun h hh => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hh
  have := hT t ht
  simp only [HoldsT, thrHyp, finRange_six, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  simp only [Fin.sum_univ_six] at this
  linarith

theorem ExcludedFor.mono {𝒢 : Set AvgTriple} {R R' : Set Table} (hsub : R ⊆ R')
    (h : ExcludedFor 𝒢 R') : ExcludedFor 𝒢 R :=
  fun Ω _ μ _ J u v hadm havg hR => h Ω μ J u v hadm havg (hsub hR)

theorem Excluded.mono {R R' : Set Table} (hsub : R ⊆ R') (h : Excluded R') : Excluded R :=
  fun Ω _ μ _ J u v hadm hR => h Ω μ J u v hadm (hsub hR)

/-! ### Regions excluded by certificates -/

theorem tsupp_iff {m : Nat} {D : Table} (hS : tsupp D = maskSet m) :
    ∀ a b, 0 < D a b ↔ (a, b) ∈ cellsOfMask m := by
  intro a b
  rw [mem_cellsOfMask, ← hS, mem_tsupp]

/-- A region excluded by a row-dichotomy pair (paper Proposition 5.6). -/
theorem excludedReg_of_checkDich {j1 l1 j2 l2 : String} {m : Nat} {H : List TableHyp}
    {Tc Z : Col × Col} {c r a : Col} {F : List (List Col)} {d : ℕ}
    (h : checkDich j1 l1 j2 l2 (cellsOfMask m) H Tc Z c r a F d = true) (hd : 3 ≤ d)
    (hd6 : d ≤ 6) : Excluded (hReg (maskSet m) H) := by
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ ⟨hS, hH⟩
  exact no_record_of_checkDich h hd μ J hbal hrf (hcov.mono hd6) u v hrec (tsupp_iff hS) hH

/-- A region excluded by one instance without mixed rows (paper Theorem 5.3(ii)). -/
theorem excludedReg_of_checkCertH {json lrat : String} {m : Nat} {H : List TableHyp} {d : ℕ}
    (h : checkCertH json lrat (cellsOfMask m) H d = true) (hd6 : d ≤ 6) :
    Excluded (hReg (maskSet m) H) := by
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ ⟨hS, hH⟩
  exact no_record_of_checkCertH h μ J hbal hrf (hcov.mono hd6) u v hrec (tsupp_iff hS) hH

/-- A region excluded for `𝒢`-averaging families by six averaging instances (paper Theorem 6.2). -/
theorem excludedForReg_of_checkCertAvg {𝒢 : Set AvgTriple} {jsons lrats : Col → String}
    {m : Nat} {H : List TableHyp} {σ : Col × Col} {g : Col → Col → Col → Int} {kn kd c : Int}
    {R C : List Int} {d : ℕ}
    (h : ∀ a : Col, checkCertAvg (jsons a) (lrats a) (cellsOfMask m) H σ a g kn kd c R C d = true)
    (hd6 : d ≤ 6) (hG : (⟨2, g2 g, (kn : ℚ) / kd⟩ : AvgTriple) ∈ 𝒢) :
    ExcludedFor 𝒢 (hReg (maskSet m) H) := by
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ havg ⟨hS, hH⟩
  exact no_record_of_checkCertAvg h μ J hbal hrf (hcov.mono hd6) 𝒢 havg hG u v hrec
    (tsupp_iff hS) hH

theorem excludedForReg_of_checkAvgAll {𝒢 : Set AvgTriple} {jsons lrats : Col → String}
    {m : Nat} {H : List TableHyp} {σ : Col × Col} {g : Col → Col → Col → Int} {kn kd c : Int}
    {R C : List Int} {d : ℕ}
    (h : checkAvgAll jsons lrats (cellsOfMask m) H σ g kn kd c R C d = true)
    (hd6 : d ≤ 6) (hG : (⟨2, g2 g, (kn : ℚ) / kd⟩ : AvgTriple) ∈ 𝒢) :
    ExcludedFor 𝒢 (hReg (maskSet m) H) :=
  excludedForReg_of_checkCertAvg
    (fun a => List.all_eq_true.mp h a (List.mem_finRange a)) hd6 hG

/-! ### Orders, the stabiliser, linear forms -/

theorem mem_allWords : ∀ l : List Col, l ∈ allWords l.length
  | [] => by simp [allWords]
  | x :: l => by
    simp only [List.length_cons, allWords, List.mem_flatMap, List.mem_map]
    exact ⟨l, mem_allWords l, x, List.mem_finRange x, rfl⟩

theorem mem_allCells (t : Col × Col) : t ∈ allCells := by
  simp [allCells]

theorem injOk_of_perm {L : List Col} (h : L.Perm (List.finRange 6)) : injOk L = true := by
  have hn : L.Nodup := h.nodup_iff.mpr (List.nodup_finRange 6)
  have hl : L.length = 6 := by rw [h.length_eq, List.length_finRange]
  simp only [injOk, List.all_eq_true, List.mem_finRange, true_implies]
  intro x y
  have hx : x.val < L.length := by rw [hl]; exact x.isLt
  have hy : y.val < L.length := by rw [hl]; exact y.isLt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy, Option.getD_some, Option.getD_some]
  by_cases hxy : x = y
  · subst hxy; simp
  · have : L[x.val] ≠ L[y.val] := fun he =>
      hxy (Fin.ext ((hn.getElem_inj_iff).mp he))
    simp [this, hxy]

theorem inj_of_injOk {ρ : List Col} (h : injOk ρ = true) :
    Function.Injective fun x : Col => ρ.getD x.val 0 := by
  intro x y hxy
  simp only [injOk, List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h x y
  simp only at hxy
  rw [hxy] at this
  simpa using this

/-- **Every table has an order of its diagonal**: the colours sorted by `D(a, a)`, largest first. -/
theorem exists_order (D : Table) :
    ∃ L ∈ perms6, ∀ x y : Col, L.idxOf x ≤ L.idxOf y → D y y ≤ D x x := by
  classical
  let le : Col → Col → Bool := fun a b => decide (D b b ≤ D a a)
  let L := (List.finRange 6).mergeSort le
  have hp : L.Perm (List.finRange 6) := List.mergeSort_perm _ _
  have hs : L.Pairwise (fun a b => le a b = true) := by
    refine List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _
    · simp only [le, decide_eq_true_eq] at hab hbc ⊢
      linarith
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  have hl : L.length = 6 := by rw [hp.length_eq, List.length_finRange]
  refine ⟨L, ?_, ?_⟩
  · simp only [perms6, List.mem_filter]
    refine ⟨?_, injOk_of_perm hp⟩
    rw [← hl]
    exact mem_allWords L
  · intro x y hxy
    have hx : x ∈ L := hp.mem_iff.mpr (List.mem_finRange x)
    have hy : y ∈ L := hp.mem_iff.mpr (List.mem_finRange y)
    have hxl := List.idxOf_lt_length_iff.mpr hx
    have hyl := List.idxOf_lt_length_iff.mpr hy
    rcases Nat.lt_or_eq_of_le hxy with hlt | heq
    · have := List.pairwise_iff_getElem.mp hs _ _ hxl hyl hlt
      rw [List.getElem_idxOf, List.getElem_idxOf] at this
      simpa [le] using this
    · have : x = y := by
        have h1 := List.getElem_idxOf hxl
        have h2 := List.getElem_idxOf hyl
        simp only [heq] at h1
        exact h1.symm.trans h2
      subst this
      exact le_refl _

theorem sum_map_coef (l : List ((Col × Col) × Int)) (f : Col × Col → Col × Col) (D : Table) :
    (l.map fun e => (e.2 : ℝ) * D (f e.1).1 (f e.1).2).sum
      = ∑ t : Col × Col, (coefAt l f t : ℝ) * D t.1 t.2 := by
  induction l with
  | nil => simp [coefAt]
  | cons e l ih =>
    have hc : ∀ t, (coefAt (e :: l) f t : ℝ) = (if f e.1 = t then (e.2 : ℝ) else 0) + coefAt l f t := by
      intro t
      simp only [coefAt, List.map_cons, List.sum_cons]
      push_cast
      split_ifs <;> simp
    simp only [List.map_cons, List.sum_cons, ih, hc, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem holdsT_iff_coef (h : TableHyp) (D : Table) :
    HoldsT h D ↔ (h.2 : ℝ) / 6 ≤ ∑ t : Col × Col, (coefAt h.1 id t : ℝ) * D t.1 t.2 := by
  rw [← sum_map_coef]
  rfl

theorem holdsT_diag {i j : Col} {D : Table} : HoldsT (diagHyp (i, j)) D ↔ D j j ≤ D i i := by
  simp only [HoldsT, diagHyp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  constructor <;> intro h <;> linarith

theorem diagOf_spec {h : TableHyp} {p : Col × Col} (hp : diagOf h = some p) : h = diagHyp p := by
  unfold diagOf at hp
  split at hp
  · split_ifs at hp with hh
    cases hp
    exact hh
  · cases hp

theorem actC_diag (ρ : List Col) (e : Bool) (i : Col) :
    actC ρ e (i, i) = (ρ.getD i.val 0, ρ.getD i.val 0) := by
  cases e <;> rfl

/-- The image of a hypothesis under `(ρ, e)`, if it is a hypothesis `c` of the context
(`imgOk`), holds for `D ∘ (ρ, e)` when `c` holds for `D`. -/
theorem holdsT_img {ρ : List Col} {e : Bool} {h c : TableHyp} {D : Table}
    (hi : imgOk ρ e h c = true) (hc : HoldsT c D) :
    HoldsT h (fun a b => D (actC ρ e (a, b)).1 (actC ρ e (a, b)).2) := by
  simp only [imgOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hi
  obtain ⟨hk, hco⟩ := hi
  rw [holdsT_iff_coef] at hc
  have h1 := sum_map_coef h.1 (actC ρ e) D
  have hsum : ∑ t : Col × Col, (coefAt h.1 (actC ρ e) t : ℝ) * D t.1 t.2
      = ∑ t : Col × Col, (coefAt c.1 id t : ℝ) * D t.1 t.2 :=
    Finset.sum_congr rfl fun t _ => by rw [hco t (mem_allCells t)]
  have hk' : (h.2 : ℝ) ≤ c.2 := by exact_mod_cast hk
  show (h.2 : ℝ) / 6 ≤ (h.1.map fun e' => (e'.2 : ℝ) * D (actC ρ e e'.1).1 (actC ρ e e'.1).2).sum
  rw [h1, hsum]
  linarith

/-- **The cover of the tables satisfying the context** (order method): if `coverOk m Ctx regs`,
every table `D` satisfying `Ctx` has an element `g` of `stabList m` and a region `H` of the cover
such that `D ∘ g` satisfies `H`. -/
theorem cover_table {m : Nat} {Ctx : List TableHyp} {regs : List (List TableHyp)}
    (hc : coverOk m Ctx regs = true) (D : Table) (hCtx : ∀ h ∈ Ctx, HoldsT h D) :
    ∃ g ∈ stabList m, ∃ H ∈ regs, ∀ h ∈ H,
      HoldsT h (fun a b => D (actC g.1 g.2 (a, b)).1 (actC g.1 g.2 (a, b)).2) := by
  obtain ⟨L, hL, hord⟩ := exists_order D
  simp only [coverOk, List.all_eq_true, List.any_eq_true] at hc
  obtain ⟨g, hg, H, hH, hall⟩ := hc L hL
  refine ⟨g, hg, H, hH, fun h hh => ?_⟩
  have := hall h hh
  simp only [holdsIn, Bool.or_eq_true, List.any_eq_true] at this
  rcases this with hd | ⟨c, hcC, hi⟩
  · split at hd
    · rename_i p hp
      rw [diagOf_spec hp, holdsT_diag]
      simp only [actC_diag]
      exact hord _ _ (by simpa using hd)
    · cases hd
  · exact holdsT_img hi (hCtx c hcC)

theorem stab_spec {m : Nat} {g : List Col × Bool} (hg : g ∈ stabList m) :
    Function.Injective (fun x : Col => g.1.getD x.val 0) ∧ fixesOk m g.1 g.2 = true := by
  simp only [stabList, List.mem_filter, List.mem_flatMap, perms6, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  obtain ⟨⟨ρ, ⟨_, hρ⟩, hgρ⟩, hfix⟩ := hg
  rcases hgρ with rfl | rfl
  · exact ⟨inj_of_injOk hρ, hfix⟩
  · exact ⟨inj_of_injOk hρ, hfix⟩

/-- The table of `γ(u, v)`, `γ = (σ⁻¹, e)`, read through `actC` (paper Lemma 4.5). -/
theorem table_actPair_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (σ : Equiv.Perm (Fin 6))
    (ρ : List Col) (hσ : ∀ x, σ x = ρ.getD x.val 0) (e : Bool) (u v : Ω → Fin 6) (a b : Fin 6) :
    table μ (actPair (σ.symm, e) u v).1 (actPair (σ.symm, e) u v).2 a b
      = table μ u v (actC ρ e (a, b)).1 (actC ρ e (a, b)).2 := by
  cases e
  · simp only [actPair, Bool.false_eq_true, ↓reduceIte, actC]
    rw [table_perm', Equiv.symm_symm, hσ, hσ]
  · simp only [actPair, ↓reduceIte, actC]
    rw [table_perm', Equiv.symm_symm, hσ, hσ, table_comm]

/-- **Transport**: a table of the context region of a checked cover is mapped by some element of
`Γ` into a region of the cover (with the same support). -/
theorem transport {m : Nat} {Ctx : List TableHyp} {regs : List (List TableHyp)}
    (hc : coverOk m Ctx regs = true) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Fin 6} (hR : table μ u v ∈ hReg (maskSet m) Ctx) :
    ∃ γ : Gam, ∃ H ∈ regs, table μ (actPair γ u v).1 (actPair γ u v).2 ∈ hReg (maskSet m) H := by
  obtain ⟨hS, hCtx⟩ := hR
  obtain ⟨g, hg, H, hH, hHold⟩ := cover_table hc (table μ u v) hCtx
  obtain ⟨hinj, hfix⟩ := stab_spec hg
  let σ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective (fun x : Col => g.1.getD x.val 0) (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ x, σ x = g.1.getD x.val 0 := fun x => rfl
  have heq : table μ (actPair (σ.symm, g.2) u v).1 (actPair (σ.symm, g.2) u v).2
      = fun a b => table μ u v (actC g.1 g.2 (a, b)).1 (actC g.1 g.2 (a, b)).2 := by
    funext a b
    exact table_actPair_symm σ g.1 hσ g.2 u v a b
  refine ⟨(σ.symm, g.2), H, hH, ?_, ?_⟩
  · rw [heq]
    ext s
    rw [mem_tsupp, mem_maskSet]
    have h1 : 0 < table μ u v (actC g.1 g.2 (s.1, s.2)).1 (actC g.1 g.2 (s.1, s.2)).2
        ↔ actC g.1 g.2 (s.1, s.2) ∈ maskSet m := by
      rw [← hS, mem_tsupp]
    rw [h1, mem_maskSet]
    simp only [fixesOk, List.all_eq_true, beq_iff_eq] at hfix
    have := hfix (s.1, s.2) (mem_allCells _)
    simp only [idx]
    rw [this]
  · rw [heq]
    exact hHold

/-- **The cover lemma.**  If `coverOk m Ctx regs` and every region of the cover is excluded, then
the region `𝓡(S, Ctx)` is excluded. -/
theorem Excluded.of_coverOk {m : Nat} {Ctx : List TableHyp} {regs : List (List TableHyp)}
    (hc : coverOk m Ctx regs = true) (h : ∀ H ∈ regs, Excluded (hReg (maskSet m) H)) :
    Excluded (hReg (maskSet m) Ctx) := by
  intro Ω _ μ _ J u v hadm hR
  obtain ⟨γ, H, hH, hmem⟩ := transport hc hR
  exact h H hH Ω μ _ _ _ (hadm.act γ) hmem

/-- The cover lemma for `𝒢`-averaging families (`𝒢` closed under renaming). -/
theorem ExcludedFor.of_coverOk {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢) {m : Nat}
    {Ctx : List TableHyp} {regs : List (List TableHyp)} (hc : coverOk m Ctx regs = true)
    (h : ∀ H ∈ regs, ExcludedFor 𝒢 (hReg (maskSet m) H)) :
    ExcludedFor 𝒢 (hReg (maskSet m) Ctx) := by
  intro Ω _ μ _ J u v hadm havg hR
  obtain ⟨γ, H, hH, hmem⟩ := transport hc hR
  exact h H hH Ω μ _ _ _ (hadm.act γ) (averaging_perm h𝒢 γ.1 havg) hmem

/-! ### Splits -/

theorem holdsT_or_of_negOk {h₁ h₂ : TableHyp} (hn : negOk h₁ h₂ = true) (D : Table) :
    HoldsT h₁ D ∨ HoldsT h₂ D := by
  simp only [negOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hn
  obtain ⟨hk, hco⟩ := hn
  rw [holdsT_iff_coef, holdsT_iff_coef]
  have hsum : ∑ t : Col × Col, (coefAt h₂.1 id t : ℝ) * D t.1 t.2
      = -∑ t : Col × Col, (coefAt h₁.1 id t : ℝ) * D t.1 t.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hco t (mem_allCells t)]
    push_cast
    ring
  have hk' : (h₂.2 : ℝ) ≤ -h₁.2 := by exact_mod_cast hk
  rw [hsum]
  by_contra hcon
  push Not at hcon
  linarith [hcon.1, hcon.2]

/-- A region is the union of its two halves along opposite hypotheses. -/
theorem Excluded.split {S : Finset Cell} {Ctx : List TableHyp} {h₁ h₂ : TableHyp}
    (hn : negOk h₁ h₂ = true) (h1 : Excluded (hReg S (h₁ :: Ctx)))
    (h2 : Excluded (hReg S (h₂ :: Ctx))) : Excluded (hReg S Ctx) := by
  intro Ω _ μ _ J u v hadm ⟨hS, hCtx⟩
  rcases holdsT_or_of_negOk hn (table μ u v) with h | h
  · exact h1 Ω μ J u v hadm ⟨hS, List.forall_mem_cons.2 ⟨h, hCtx⟩⟩
  · exact h2 Ω μ J u v hadm ⟨hS, List.forall_mem_cons.2 ⟨h, hCtx⟩⟩

theorem ExcludedFor.split {𝒢 : Set AvgTriple} {S : Finset Cell} {Ctx : List TableHyp}
    {h₁ h₂ : TableHyp} (hn : negOk h₁ h₂ = true) (h1 : ExcludedFor 𝒢 (hReg S (h₁ :: Ctx)))
    (h2 : ExcludedFor 𝒢 (hReg S (h₂ :: Ctx))) : ExcludedFor 𝒢 (hReg S Ctx) := by
  intro Ω _ μ _ J u v hadm havg ⟨hS, hCtx⟩
  rcases holdsT_or_of_negOk hn (table μ u v) with h | h
  · exact h1 Ω μ J u v hadm havg ⟨hS, List.forall_mem_cons.2 ⟨h, hCtx⟩⟩
  · exact h2 Ω μ J u v hadm havg ⟨hS, List.forall_mem_cons.2 ⟨h, hCtx⟩⟩

end Erdos811.Cover
