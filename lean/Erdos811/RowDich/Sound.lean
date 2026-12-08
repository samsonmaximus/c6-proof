/-
The row dichotomy (paper §5.6, Proposition 5.6 `prop:dich`), soundness of the checker of
`Erdos811/RowDich/Check.lean`.

* `exists_type_of_checkCertC1`: an accepted instance (C1) says: for every word `w` of the family
  with the type `(Z, a)` present in `(u, v, w)`, some type of `F` is present in `(u, v, w)`.  (The
  configuration lemma with a free choice, `exists_config_from`, puts `w` at the coverage word
  number `0`; the other coverage words are chosen by covering; then the zero row would hold, and
  the engine (paper Theorem 5.3(i)) refutes the configuration.)
* `no_record_of_checkDich`: Proposition 5.6, steps (a)–(e).
* `excluded_thrRegion_of_core`, `excluded_of_checkDichRegion`: the region `t`-thresholds `T`
  of `𝒟(S)` is excluded (paper Definition 4.6); the order hypotheses `D(i,i) ≥ D(j,j)` of the
  files are removed by the maximal image in the stabiliser of `S`, as in
  `Census.excludedFor_of_checkAvgRegion`.
-/
import Erdos811.RowDich.Check
import Erdos811.Census.AvgSingle

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.RowDich

open Erdos811.Engine Erdos811.Census

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Covering for a pair of words. -/
theorem cover_two {μ : Measure Ω} {J : Set (Ω → Fin 6)} {d : ℕ} (hcov : Covering μ d J)
    (hd : 2 ≤ d) {p q : Ω → Fin 6} (hp : p ∈ J) (hq : q ∈ J) {a b : Fin 6}
    (h : 0 < μ.real {x | p x = a ∧ q x = b}) (e : Fin 6) :
    ∃ w ∈ J, 0 < μ.real {x | p x = a ∧ q x = b ∧ w x = e} := by
  obtain ⟨w, hw, hpos⟩ := hcov 2 hd ![p, q] (fun i => by fin_cases i <;> assumption) ![a, b]
    (by convert h using 2; ext x; simp [Fin.forall_fin_two]) e
  refine ⟨w, hw, ?_⟩
  convert hpos using 2
  ext x
  simp [Fin.forall_fin_two, and_assoc]

/-- Covering for a triple of words. -/
theorem cover_three {μ : Measure Ω} {J : Set (Ω → Fin 6)} {d : ℕ} (hcov : Covering μ d J)
    (hd : 3 ≤ d) {p q s : Ω → Fin 6} (hp : p ∈ J) (hq : q ∈ J) (hs : s ∈ J) {a b c : Fin 6}
    (h : 0 < μ.real {x | p x = a ∧ q x = b ∧ s x = c}) (e : Fin 6) :
    ∃ w ∈ J, 0 < μ.real {x | p x = a ∧ q x = b ∧ s x = c ∧ w x = e} := by
  obtain ⟨w, hw, hpos⟩ := hcov 3 hd ![p, q, s] (fun i => by fin_cases i <;> assumption)
    ![a, b, c] (by convert h using 2; ext x; simp [Fin.forall_fin_succ]) e
  refine ⟨w, hw, ?_⟩
  convert hpos using 2
  ext x
  simp [Fin.forall_fin_succ, and_assoc]

/-- **The instance (C1)**: if `checkCertC1` accepts, then in a rainbow-free `d`-covering family
of balanced words with a pair of record `(u, v)` whose table has support `S` and satisfies `H`,
every word `w` of the family with the type `(Z, a)` present in `(u, v, w)` has some type of `F`
present in `(u, v, w)`. -/
theorem exists_type_of_checkCertC1 {json lrat : String} {S : List (Col × Col)}
    {H : List TableHyp} {Z : Col × Col} {a : Col} {F : List (List Col)} {d : ℕ}
    (h : checkCertC1 json lrat S H Z a F d = true)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6))
    (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J) (hcov : Covering μ d J)
    (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v)
    (w : Ω → Fin 6) (hw : w ∈ J) (hZ : 0 < μ.real {x | u x = Z.1 ∧ v x = Z.2 ∧ w x = a}) :
    ∃ τ ∈ F, 0 < μ.real {x | u x = τ.getD 0 0 ∧ v x = τ.getD 1 0 ∧ w x = τ.getD 2 0} := by
  unfold checkCertC1 at h
  split at h
  swap
  · cases h
  rename_i L _
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hSeq, hPeq⟩, hh⟩, hdef⟩, hW1⟩, hmr⟩, hlen⟩, hc⟩ := h
  have hleg : L.I.legal d = true := by
    simp only [check, Bool.and_eq_true] at hc
    exact hc.1.1.1
  obtain ⟨wdef, hwdef, hbc⟩ : ∃ wdef, L.I.defs[0]? = some wdef
      ∧ (wdef.base, wdef.col) = ([((0 : Wd L.k), Z.1), (1, Z.2)], a) := by
    cases hd : L.I.defs[0]? with
    | none => simp [hd] at hdef
    | some wdef => exact ⟨wdef, rfl, by simpa [hd] using hdef⟩
  simp only [Prod.mk.injEq] at hbc
  have hsz : 0 < L.I.defs.size := by
    by_contra hcon
    rw [Array.getElem?_eq_none (by omega)] at hwdef
    cases hwdef
  have hk0 : 0 < L.k := by
    have : L.I.defs.size ≤ L.k := Inst.legal_size hleg
    omega
  have hx : (wix L.k 0).val = 2 := wix_val hk0
  have hx0 : wix L.k 0 ≠ 0 := fun heq => by
    have := congrArg Fin.val heq
    rw [hx] at this
    simp at this
  have hx1 : wix L.k 0 ≠ 1 := fun heq => by
    have := congrArg Fin.val heq
    rw [hx] at this
    simp at this
  by_contra hcon
  push Not at hcon
  let wd0 : Wd L.k → Ω → Fin 6 := fun x => if x = 0 then u else if x = 1 then v else w
  have h00 : wd0 0 = u := by simp [wd0]
  have h01 : wd0 1 = v := by
    have : (1 : Wd L.k) ≠ 0 := by simp
    simp [wd0, this]
  have h02 : wd0 (wix L.k 0) = w := by simp [wd0, hx0, hx1]
  obtain ⟨wd, hmem, h0, h1, hfix, hcover⟩ :=
    exists_config_from (μ := μ) (J := J) (u := u) (v := v) (I := L.I) hleg hcov 1 wd0
      (fun x => by
        simp only [wd0]
        split_ifs
        · exact hrec.1
        · exact hrec.2.1
        · exact hw)
      h00 h01 hsz
      (fun j hj wdef' hdef' _ => by
        have hj0 : j = 0 := by omega
        subst hj0
        have hdd : L.I.defs[0]? = some wdef' := hdef'
        rw [hwdef] at hdd
        cases hdd
        have : cls wd0 (wdef.cov 0) = {x | u x = Z.1 ∧ v x = Z.2 ∧ w x = a} := by
          ext x
          simp [cls, WordDef.cov, hbc.1, hbc.2, h00, h01, h02]
        rw [Present, this]
        exact hZ)
  have h2 : wd (wix L.k 0) = w := by rw [hfix 0 (by omega)]; exact h02
  refine check_sound_ctx hc (wd := wd)
    { bal := hbal, rf := hrf, record := hrec,
      supp := by rw [hSeq]; exact fun a b => (hS a b).mp,
      pos := by rw [hPeq]; exact fun a b => (hS a b).mpr,
      mem := hmem, w0 := h0, w1 := h1, cover := hcover,
      hyp := hyps_hold hleg hh hH wd h0 h1, mrow := fun i r hr => ?_ }
  have hr' : r = zeroRow F := by
    have hmem' : r ∈ L.I.mrows.toList := by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hr
    rw [hmr] at hmem'
    simpa using hmem'
  subst hr'
  have hzero : ∀ τ ∈ F, μ.real (cls wd ((L.I.W 1).zip τ)) = 0 := by
    intro τ hτ
    have h3 := hlen τ hτ
    match τ, h3, hτ with
    | [s1, s2, s3], _, hτ' =>
      have hset : cls wd ((L.I.W 1).zip [s1, s2, s3]) = {x | u x = s1 ∧ v x = s2 ∧ w x = s3} := by
        ext x
        simp [cls, hW1, h0, h1, h2]
      rw [hset]
      exact le_antisymm (by simpa using hcon _ hτ') measureReal_nonneg
  unfold RowHolds rowVal zeroRow
  simp only [List.map_map]
  have : (F.map ((fun e : Nat × List Col × Int =>
      (e.2.2 : ℝ) * μ.real (cls wd ((L.I.W e.1).zip e.2.1))) ∘
      fun τ => ((1 : Nat), τ, (-1 : Int)))).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp, hzero τ hτ, mul_zero]
  rw [this]
  simp

/-- **Row dichotomy** (paper Proposition 5.6): if `checkDich` accepts a pair (C1), (C2) for
coverage depth `d ≥ 3`, then no rainbow-free `d`-covering family of balanced words on a
probability space has a pair of record `(u, v)` whose table has support `S` and satisfies the
hypotheses `H`. -/
theorem no_record_of_checkDich {j1 l1 j2 l2 : String} {S : List (Col × Col)} {H : List TableHyp}
    {T Z : Col × Col} {c r a : Col} {F : List (List Col)} {d : ℕ}
    (h : checkDich j1 l1 j2 l2 S H T Z c r a F d = true) (hd : 3 ≤ d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6))
    (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J) (hcov : Covering μ d J)
    (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v) : False := by
  simp only [checkDich, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hT, hdich⟩, h2⟩, h1⟩ := h
  have hTpos : 0 < μ.real {x | u x = T.1 ∧ v x = T.2} :=
    (hS T.1 T.2).mpr (List.contains_iff_mem.mp hT)
  -- (a) a word `w'` with `(T, c)` present in `(u, v, w')`
  obtain ⟨w', hw', hw'pos⟩ := cover_two hcov (by omega) hrec.1 hrec.2.1 hTpos c
  -- (b) the instance (C2): `(Z, r)` is present in `(u, v, w')`
  have hb := zero_row_of_checkCertZ h2 μ J hbal hrf u v hrec hS hH w' hw' hw'pos
  -- (c) a word `w` with `(Z, r, a)` present in `(u, v, w', w)`
  obtain ⟨w, hw, hwpos⟩ := cover_three hcov hd hrec.1 hrec.2.1 hw' hb a
  have hZa : 0 < μ.real {x | u x = Z.1 ∧ v x = Z.2 ∧ w x = a} :=
    lt_of_lt_of_le hwpos (measureReal_mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩)
  have hra : 0 < table μ w' w r a :=
    lt_of_lt_of_le hwpos (measureReal_mono fun x hx => ⟨hx.2.2.1, hx.2.2.2⟩)
  -- (e) the instance (C1): some type of `F` is present in `(u, v, w)`
  obtain ⟨τ, hτ, hτpos⟩ := exists_type_of_checkCertC1 h1 μ J hbal hrf hcov u v hrec hS hH w hw hZa
  -- (d) and this type closes a rainbow hexagon on `u, w', w` or on `v, w', w`
  have hx := List.all_eq_true.mp hdich τ hτ
  simp only [hexOk, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hu | hv
  · refine hrf u hrec.1 w' hw' w hw _ _ _ _ _ _ hu ⟨?_, ?_, hra⟩
    · exact lt_of_lt_of_le hτpos (measureReal_mono fun x hx => ⟨hx.1, hx.2.2⟩)
    · exact lt_of_lt_of_le hw'pos (measureReal_mono fun x hx => ⟨hx.1, hx.2.2⟩)
  · refine hrf v hrec.2.1 w' hw' w hw _ _ _ _ _ _ hv ⟨?_, ?_, hra⟩
    · exact lt_of_lt_of_le hτpos (measureReal_mono fun x hx => ⟨hx.2.1, hx.2.2⟩)
    · exact lt_of_lt_of_le hw'pos (measureReal_mono fun x hx => ⟨hx.2.1, hx.2.2⟩)

/-- A leaf `x` of the support (`leafOk`): for a table of balanced words with this support,
`D(0,x) = λ - D(x,x)` and `D(x,0) = λ - D(x,x)` (the line sums of `x`). -/
theorem leaf_table {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : Ω → Fin 6}
    (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q) {m : Nat}
    (hS : ∀ a b, 0 < table μ p q a b ↔ (a, b) ∈ cellsOfMask m) {x : Col}
    (hx : leafOk m x = true) :
    table μ p q 0 x = 1 / 6 - table μ p q x x ∧ table μ p q x 0 = 1 / 6 - table μ p q x x := by
  simp only [leafOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq] at hx
  obtain ⟨hx0, hx⟩ := hx
  have hzero : ∀ a b : Col, ¬ m.testBit (6 * a.val + b.val) = true → table μ p q a b = 0 := by
    intro a b hab
    refine le_antisymm (not_lt.mp fun hlt => hab ?_) (table_nonneg a b)
    have := (hS a b).mp hlt
    rw [mem_cellsOfMask, mem_maskSet] at this
    exact this
  have hcol : ∀ a, a ≠ 0 → a ≠ x → table μ p q a x = 0 := fun a ha0 hax =>
    hzero a x (by rw [(hx a).1]; simp [ha0, hax])
  have hrow : ∀ a, a ≠ 0 → a ≠ x → table μ p q x a = 0 := fun a ha0 hax =>
    hzero x a (by rw [(hx a).2]; simp [ha0, hax])
  have h0x : (0 : Col) ≠ x := fun e => hx0 e.symm
  constructor
  · have hsum := sum_table_col_balanced hp hq x
    rw [Finset.sum_eq_add (0 : Col) x h0x (fun c _ hc => hcol c hc.1 hc.2) (by simp)
      (by simp)] at hsum
    linarith
  · have hsum := sum_table_row_balanced hp hq x
    rw [Finset.sum_eq_add (0 : Col) x h0x (fun c _ hc => hrow c hc.1 hc.2) (by simp)
      (by simp)] at hsum
    linarith

/-- **A region of a single support from a statement about its pairs of record** (paper §5.7, the
order; the scheme `S(θ)`, §6.3).  Suppose that no admissible triple has a table with support
`S = maskSet m` that satisfies the hypotheses `H`, each of which is an order hypothesis of `P`, a
leaf hypothesis of a pair of `P` (`leafHyp`), or a threshold of `T`, and the order pairs are
admissible (`orderOk`: the transpositions fix `S`, acyclic by the weights `w`).  Then the region
`t`-thresholds `T` of `𝒟(S)` is excluded.  Proof: the maximal image in the stabiliser, as in
`excludedFor_of_checkAvgRegion`; a leaf hypothesis follows from the order hypothesis of its pair
by `leaf_table`. -/
theorem excluded_thrRegion_of_core {m : Nat} {P : List (Col × Col)} {T : List (Int × Int)}
    {w : List Int} {H : List TableHyp} (hok : orderOk m w P = true)
    (hH : hypsOk m H P T = true)
    (core : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6), Admissible μ J u v →
      (∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ cellsOfMask m) → (∀ t ∈ H, t.Holds μ u v) → False) :
    Excluded (thrRegion (maskSet m) T) := by
  classical
  simp only [orderOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  simp only [hypsOk, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hH
  intro Ω _ μ _ J u v hadm ⟨hS, hT⟩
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
  have hadm' := hadm.act γ
  have hS' : ∀ a b, 0 < table μ (π ∘ u) (π ∘ v) a b ↔ (a, b) ∈ cellsOfMask m := by
    intro a b
    rw [mem_cellsOfMask, show maskSet m = S from rfl, ← hsupp, mem_supp]
  let E : Fin 6 → ℝ := fun a => table μ (π ∘ u) (π ∘ v) a a
  -- the order hypotheses hold for the maximal image
  have hdiag : ∀ p ∈ P, E p.2 ≤ E p.1 := by
    intro p hp
    obtain ⟨hfix, hw⟩ := hok p hp
    have hij : p.1 ≠ p.2 := fun e => by rw [e] at hw; exact lt_irrefl _ hw
    have hσG : Equiv.swap p.1 p.2 * π ∈ G := by
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      have := gimg_gmul (Equiv.swap p.1 p.2, false) (π, false) S
      simp only [gmul, Bool.xor_false] at this
      rw [this, hπS]
      exact gimg_swap_of_swapFixes hfix
    have hle := hmax _ hσG
    have hf : f (Equiv.swap p.1 p.2 * π) = ∑ a, W a * E (Equiv.swap p.1 p.2 a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Equiv.Perm.coe_mul, E]
      rw [Function.comp_assoc, Function.comp_assoc, table_perm', Equiv.symm_swap]
    have hdiff := sum_swap_sub W E hij
    have hWij : W p.2 < W p.1 := by simp only [W]; exact_mod_cast hw
    have h2 : ∑ a, W a * (E (Equiv.swap p.1 p.2 a) - E a) ≤ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hf]
      exact sub_nonpos.mpr hle
    rw [hdiff] at h2
    nlinarith
  refine core Ω μ _ (π ∘ u) (π ∘ v) hadm' hS' ?_
  intro t ht
  rcases hH t ht with (ht | ht) | ⟨p, hp, ⟨hl1, hl2⟩, ht | ht⟩
  · -- an order hypothesis
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    have := hdiag p hp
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
    linarith
  all_goals
    -- a leaf hypothesis
    have hd := hdiag p hp
    obtain ⟨hc1, hr1⟩ := leaf_table (hadm'.2.1 _ hadm'.2.2.2.2.1) (hadm'.2.1 _ hadm'.2.2.2.2.2.1) hS' hl1
    obtain ⟨hc2, hr2⟩ := leaf_table (hadm'.2.1 _ hadm'.2.2.2.2.1) (hadm'.2.1 _ hadm'.2.2.2.2.2.1) hS' hl2
    rw [hu', hv'] at hc1 hr1 hc2 hr2
    rw [ht]
    simp only [TableHyp.Holds, leafHyp, ite_true, Bool.false_eq_true, ite_false, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [E] at hd
    linarith

/-- **A region of a single support excluded by one row-dichotomy pair** (paper Proposition 5.6
with the order of §5.7): if `checkDichRegion` accepts the pair for the support of mask `m`, order
hypotheses `P` and thresholds `T`, for a coverage depth `3 ≤ d ≤ 6`, then the region
`{D ∈ 𝒟(S) : thresholds T}` is excluded (for every family: no averaging is used). -/
theorem excluded_of_checkDichRegion {j1 l1 j2 l2 : String} {m : Nat} {H : List TableHyp}
    {P : List (Col × Col)} {T : List (Int × Int)} {w : List Int} {Tc Z : Col × Col} {c r a : Col}
    {F : List (List Col)} {d : ℕ}
    (h : checkDichRegion j1 l1 j2 l2 m H P T w Tc Z c r a F d = true) (hd : 3 ≤ d) (hd6 : d ≤ 6) :
    Excluded (thrRegion (maskSet m) T) := by
  simp only [checkDichRegion, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hH⟩, hc⟩ := h
  refine excluded_thrRegion_of_core hok hH fun Ω _ μ _ J u v hadm hS hHs => ?_
  obtain ⟨_, hbal, hrf, hcov, hrec⟩ := hadm
  exact no_record_of_checkDich hc hd μ J hbal hrf (hcov.mono hd6) u v hrec hS hHs

/-- **A region of a single support excluded by one instance** (paper Theorem 5.3(ii) with the
order of §5.7). -/
theorem excluded_of_checkSingleRegion {json lrat : String} {m : Nat} {H : List TableHyp}
    {P : List (Col × Col)} {T : List (Int × Int)} {w : List Int} {d : ℕ}
    (h : checkSingleRegion json lrat m H P T w d = true) (hd6 : d ≤ 6) :
    Excluded (thrRegion (maskSet m) T) := by
  simp only [checkSingleRegion, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hH⟩, hc⟩ := h
  refine excluded_thrRegion_of_core hok hH fun Ω _ μ _ J u v hadm hS hHs => ?_
  obtain ⟨_, hbal, hrf, hcov, hrec⟩ := hadm
  exact no_record_of_checkCertH hc μ J hbal hrf (hcov.mono hd6) u v hrec hS hHs

/-- The same without thresholds: all of `𝒟(S)`. -/
theorem excluded_supp_of_checkDichRegion {j1 l1 j2 l2 : String} {m : Nat} {H : List TableHyp}
    {P : List (Col × Col)} {w : List Int} {Tc Z : Col × Col} {c r a : Col}
    {F : List (List Col)} {d : ℕ}
    (h : checkDichRegion j1 l1 j2 l2 m H P [] w Tc Z c r a F d = true) (hd : 3 ≤ d)
    (hd6 : d ≤ 6) : Excluded (suppTables (maskSet m)) := by
  rw [← thrRegion_nil]
  exact excluded_of_checkDichRegion h hd hd6

/-- The same as `excluded_supp_of_checkDichRegion` for a single instance. -/
theorem excluded_supp_of_checkSingleRegion {json lrat : String} {m : Nat} {H : List TableHyp}
    {P : List (Col × Col)} {w : List Int} {d : ℕ}
    (h : checkSingleRegion json lrat m H P [] w d = true) (hd6 : d ≤ 6) :
    Excluded (suppTables (maskSet m)) := by
  rw [← thrRegion_nil]
  exact excluded_of_checkSingleRegion h hd6

end Erdos811.RowDich
