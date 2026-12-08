/-
Averaging certificates: the step of paper Theorem 6.2 (`thm:main-avg`) that uses the six
instances of an averaging certificate, in the deterministic form of
`prover/proofs/TOP_v2.md`, Proposition A.8, steps (e), (g), (h), (i), for the identity symmetry.

If the six instances `I_0, …, I_5` of an averaging certificate with `(σ, g, κ)` are accepted,
then in a rainbow-free `d`-covering family `J` of balanced words there is no pair of record
`(u, v)` whose table has support `S` and satisfies the hypotheses `H`, **provided** some word
`w ∈ J` satisfies `G^g_(u,v)(w) ≤ Ḡ^g_(u,v) + κ λ` (which holds if `J` is averaging for a set of
triples that contains `(2, g, κ)`).

Not in this file: the symmetries (steps (c), (f) of Proposition A.8: the triples `(2, g∘ρ, κ)`
for `ρ ≠ id`, the exchange of `u` and `v`) and the cover (the hypothesis of the proposition).
-/
import Erdos811.Engine.Final

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Engine

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v w : Ω → Fin 6}

/-- The mass of the type `(a, b, c)` of the triple `(u, v, w)`. -/
noncomputable def mass3 (μ : Measure Ω) (u v w : Ω → Fin 6) (a b c : Fin 6) : ℝ :=
  μ.real {x | u x = a ∧ v x = b ∧ w x = c}

theorem mass3_nonneg (a b c : Fin 6) : 0 ≤ mass3 μ u v w a b c := measureReal_nonneg

theorem mass3_le_table [IsFiniteMeasure μ] (a b c : Fin 6) :
    mass3 μ u v w a b c ≤ table μ u v a b :=
  measureReal_mono fun _ hx => ⟨hx.1, hx.2.1⟩

/-- A present cell of `(u, v)` has a present type `(a, b, c)` in `(u, v, w)`. -/
theorem exists_mass3_pos [IsFiniteMeasure μ] {a b : Fin 6} (h : 0 < table μ u v a b) :
    ∃ c, 0 < mass3 μ u v w a b c := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ c, μ {x | u x = a ∧ v x = b ∧ w x = c} = 0 := fun c => by
    have := le_antisymm (hcon c) measureReal_nonneg
    exact (measureReal_eq_zero_iff).mp this
  have hsub : {x | u x = a ∧ v x = b} ⊆ ⋃ c, {x | u x = a ∧ v x = b ∧ w x = c} :=
    fun x hx => Set.mem_iUnion.mpr ⟨w x, hx.1, hx.2, rfl⟩
  have hz : μ {x | u x = a ∧ v x = b} = 0 := measure_mono_null hsub (measure_iUnion_null h0)
  unfold table at h
  rw [(measureReal_eq_zero_iff).mpr hz] at h
  exact lt_irrefl _ h

/-- `G^g_(u,v)(w)` as a sum over the types of `(u, v, w)`. -/
theorem avgG_two (μ : Measure Ω) (g : Col → Col → Col → ℤ) (u v w : Ω → Fin 6) :
    avgG μ (g2 g) ![u, v] w = ∑ a, ∑ b, ∑ c, (g a b c : ℝ) * mass3 μ u v w a b c := by
  have h := Equiv.sum_comp (piFinTwoEquiv fun _ => Fin 6).symm
    (fun σ : Fin 2 → Fin 6 => ∑ c : Fin 6,
      (g2 g σ c : ℝ) * μ.real {x | (∀ i, ![u, v] i x = σ i) ∧ w x = c})
  unfold avgG
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hset : {x | (∀ i, ![u, v] i x = ((piFinTwoEquiv fun _ => Fin 6).symm (a, b)) i) ∧ w x = c}
      = {x | u x = a ∧ v x = b ∧ w x = c} := by
    ext x
    simp [Fin.forall_fin_two, and_assoc]
  rw [hset]
  simp [g2, mass3]

/-- `Ḡ^g_(u,v)` as a sum over the cells of the table of `(u, v)`. -/
theorem avgGBar_two (μ : Measure Ω) (g : Col → Col → Col → ℤ) (u v : Ω → Fin 6) :
    avgGBar μ (g2 g) ![u, v]
      = ∑ a, ∑ b, table μ u v a b * ((1 / 6) * ∑ c, (g a b c : ℝ)) := by
  have h := Equiv.sum_comp (piFinTwoEquiv fun _ => Fin 6).symm
    (fun σ : Fin 2 → Fin 6 => typeMass μ ![u, v] σ * (gBar (g2 g) σ : ℝ))
  unfold avgGBar
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hset : {x | ∀ i, ![u, v] i x = ((piFinTwoEquiv fun _ => Fin 6).symm (a, b)) i}
      = {x | u x = a ∧ v x = b} := by
    ext x
    simp [Fin.forall_fin_two]
  unfold typeMass table
  rw [hset]
  simp [gBar, g2]

theorem sum_map_flatMap {α β : Type*} (S : List α) (f : α → List β) (F : β → ℝ) :
    ((S.flatMap f).map F).sum = (S.map fun s => ((f s).map F).sum).sum := by
  induction S with
  | nil => simp
  | cons a S ih => simp [List.flatMap_cons, ih]

/-- A sum over a list of cells without repetitions, for a function that vanishes outside the
list. -/
theorem list_sum_cells {S : List (Col × Col)} (hnd : S.Nodup) (F : Col × Col → ℝ)
    (h0 : ∀ s, s ∉ S → F s = 0) : (S.map F).sum = ∑ a, ∑ b, F (a, b) := by
  rw [← List.sum_toFinset F hnd, ← Fintype.sum_prod_type]
  exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => h0 s (by simpa using hs)

/-- The value of the averaging row in a configuration in which the word of node `1` is `w`. -/
theorem rowVal_avgRow {k : ℕ} (I : Inst k) (wd : Wd k → Ω → Fin 6) {x : Wd k}
    (S : List (Col × Col)) (g : Col → Col → Col → Int) (c : Int) (e : Col → Col → Int)
    (hW0 : I.W 0 = [0, 1]) (hW1 : I.W 1 = [0, 1, x]) (h0 : wd 0 = u) (h1 : wd 1 = v)
    (hx : wd x = w) :
    rowVal μ I wd (avgRow S g c e)
      = (S.map fun s => (e s.1 s.2 : ℝ) * table μ u v s.1 s.2).sum
        - (c : ℝ) * (S.map fun s => ∑ a, (g s.1 s.2 a : ℝ) * mass3 μ u v w s.1 s.2 a).sum := by
  have hc1 : ∀ (s : Col × Col) (a : Col),
      cls wd ((I.W 1).zip [s.1, s.2, a]) = {y | u y = s.1 ∧ v y = s.2 ∧ w y = a} := by
    intro s a
    ext y
    simp [cls, hW1, h0, h1, hx]
  have hc0 : ∀ (s : Col × Col),
      cls wd ((I.W 0).zip [s.1, s.2]) = {y | u y = s.1 ∧ v y = s.2} := by
    intro s
    ext y
    simp [cls, hW0, h0, h1]
  unfold rowVal avgRow
  simp only [List.map_append, List.sum_append, sum_map_flatMap, List.map_map, Function.comp_def,
    hc1, hc0]
  have e1 : ∀ s : Col × Col,
      ((List.finRange 6).map fun a =>
          ((-(c * g s.1 s.2 a) : ℤ) : ℝ) * μ.real {y | u y = s.1 ∧ v y = s.2 ∧ w y = a}).sum
        = -(c : ℝ) * ∑ a, (g s.1 s.2 a : ℝ) * mass3 μ u v w s.1 s.2 a := by
    intro s
    rw [← Fin.sum_univ_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold mass3
    push_cast
    ring
  simp only [e1, List.sum_map_mul_left]
  unfold table
  ring

/-- The averaging row is implied by the averaging inequality (paper §5.3 "Averaging rows",
§6.4): for balanced `u, v` whose table has its support in `S`, if
`6 e(s) - c ∑_a g(s,a) ≥ R(s_1) + C(s_2)` on `S` and `kd (∑ R + ∑ C) ≥ 6 c kn`, then
`G^g_(u,v)(w) ≤ Ḡ^g_(u,v) + (kn/kd) λ` implies
`∑_{s∈S} e(s) D(s) - c ∑_{s∈S,a} g(s,a) μ(s,a) ≥ 0`. -/
theorem avgRow_holds [IsProbabilityMeasure μ] {S : List (Col × Col)}
    {g : Col → Col → Col → Int} {c kn kd : Int} {e : Col → Col → Int} {R C : List Int}
    (hu : IsBalancedWord μ u) (hv : IsBalancedWord μ v)
    (hS : ∀ a b, 0 < table μ u v a b → (a, b) ∈ S) (hnd : S.Nodup) (hc : 0 < c) (hkd : 0 < kd)
    (hRC : ∀ s ∈ S, R.getD s.1.val 0 + C.getD s.2.val 0 ≤ 6 * e s.1 s.2 - c * sum6 (g s.1 s.2))
    (hk : 6 * c * kn ≤ kd * sum6 (fun i => R.getD i.val 0 + C.getD i.val 0))
    (havg : avgG μ (g2 g) ![u, v] w
      ≤ avgGBar μ (g2 g) ![u, v] + (((kn : ℚ) / kd : ℚ) : ℝ) * (1 / 6)) :
    0 ≤ (S.map fun s => (e s.1 s.2 : ℝ) * table μ u v s.1 s.2).sum
        - (c : ℝ) * (S.map fun s => ∑ a, (g s.1 s.2 a : ℝ) * mass3 μ u v w s.1 s.2 a).sum := by
  have hD0 : ∀ s : Col × Col, s ∉ S → table μ u v s.1 s.2 = 0 := fun s hs =>
    le_antisymm (not_lt.mp fun h => hs (hS _ _ h)) (table_nonneg _ _)
  have hM0 : ∀ (s : Col × Col) (a : Col), s ∉ S → mass3 μ u v w s.1 s.2 a = 0 := fun s a hs =>
    le_antisymm ((mass3_le_table _ _ _).trans (hD0 s hs).le) (mass3_nonneg _ _ _)
  -- the two list sums as sums over all cells
  have hT1 : (S.map fun s => (e s.1 s.2 : ℝ) * table μ u v s.1 s.2).sum
      = ∑ a, ∑ b, (e a b : ℝ) * table μ u v a b :=
    list_sum_cells hnd (fun s => (e s.1 s.2 : ℝ) * table μ u v s.1 s.2)
      (fun s hs => by simp [hD0 s hs])
  have hT2 : (S.map fun s => ∑ a, (g s.1 s.2 a : ℝ) * mass3 μ u v w s.1 s.2 a).sum
      = avgG μ (g2 g) ![u, v] w := by
    rw [avgG_two]
    exact list_sum_cells hnd (fun s => ∑ a, (g s.1 s.2 a : ℝ) * mass3 μ u v w s.1 s.2 a)
      (fun s hs => Finset.sum_eq_zero fun a _ => by simp [hM0 s a hs])
  rw [hT1, hT2]
  set r : Col → ℝ := fun a => ((R.getD a.val 0 : ℤ) : ℝ) with hr
  set cc : Col → ℝ := fun b => ((C.getD b.val 0 : ℤ) : ℝ) with hcc
  set gs : Col → Col → ℝ := fun a b => ∑ x, (g a b x : ℝ) with hgs
  have hgs6 : ∀ a b, ((sum6 (g a b) : ℤ) : ℝ) = gs a b := fun a b => by
    simp [sum6, Fin.sum_univ_six, hgs]
  -- termwise inequality on the cells
  have h1 : 0 ≤ ∑ a, ∑ b,
      (6 * (e a b : ℝ) - (c : ℝ) * gs a b - r a - cc b) * table μ u v a b := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    by_cases hs : (a, b) ∈ S
    · have := hRC (a, b) hs
      have h' : (((R.getD a.val 0 + C.getD b.val 0 : ℤ)) : ℝ)
          ≤ ((6 * e a b - c * sum6 (g a b) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      rw [hgs6] at h'
      exact mul_nonneg (by simp only [hr, hcc]; linarith) (table_nonneg _ _)
    · have := hD0 (a, b) hs
      simp only at this
      rw [this, mul_zero]
  have hA : ∑ a, ∑ b, (6 * (e a b : ℝ) - (c : ℝ) * gs a b - r a - cc b) * table μ u v a b
      = 6 * (∑ a, ∑ b, (e a b : ℝ) * table μ u v a b)
        - 6 * (c : ℝ) * (∑ a, ∑ b, table μ u v a b * ((1 / 6) * gs a b))
        - (∑ a, ∑ b, r a * table μ u v a b) - ∑ a, ∑ b, cc b * table μ u v a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : ∑ a, ∑ b, r a * table μ u v a b = (∑ a, r a) / 6 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, sum_table_row_balanced hu hv]
    ring
  have h3 : ∑ a, ∑ b, cc b * table μ u v a b = (∑ b, cc b) / 6 := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, sum_table_col_balanced hu hv]
    ring
  have h4 : 6 * (c : ℝ) * (kn : ℝ) ≤ (kd : ℝ) * ((∑ a, r a) + ∑ b, cc b) := by
    have h' : ((6 * c * kn : ℤ) : ℝ)
        ≤ ((kd * sum6 (fun i => R.getD i.val 0 + C.getD i.val 0) : ℤ) : ℝ) := by
      exact_mod_cast hk
    have e6 : ((sum6 (fun i => R.getD i.val 0 + C.getD i.val 0) : ℤ) : ℝ)
        = (∑ a, r a) + ∑ b, cc b := by
      simp [sum6, Fin.sum_univ_six, hr, hcc]
      ring
    push_cast at h'
    rw [e6] at h'
    exact h'
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hkd' : (0 : ℝ) < (kd : ℝ) := by exact_mod_cast hkd
  have h5 : (c : ℝ) * ((kn : ℝ) / (kd : ℝ)) * 6 ≤ (∑ a, r a) + ∑ b, cc b := by
    have : (c : ℝ) * ((kn : ℝ) / (kd : ℝ)) * 6 = 6 * (c : ℝ) * (kn : ℝ) / (kd : ℝ) := by ring
    rw [this, div_le_iff₀ hkd']
    linarith
  rw [avgGBar_two] at havg
  have h6 := mul_le_mul_of_nonneg_left havg hc'.le
  rw [hA, h2, h3] at h1
  have hκ : (((kn : ℚ) / kd : ℚ) : ℝ) = (kn : ℝ) / (kd : ℝ) := by push_cast; rfl
  rw [hκ] at h6
  simp only [hgs] at h1
  nlinarith [h1, h5, h6]

/-- What the checker of an averaging instance has tested. -/
theorem checkCertAvg_spec {json lrat : String} {S : List (Col × Col)} {H : List TableHyp}
    {σ : Col × Col} {a : Col} {g : Col → Col → Col → Int} {kn kd c : Int} {R C : List Int} {d : ℕ}
    (h : checkCertAvg json lrat S H σ a g kn kd c R C d = true) :
    ∃ (L : Loaded) (e : Col → Col → Int),
      L.I.S = S ∧ L.I.pos = S ∧ S.Nodup ∧ σ ∈ S ∧ L.I.hyps.toList = H.map TableHyp.toRow
      ∧ (L.I.defs[0]?).map (fun w => (w.base, w.col)) = some ([(0, σ.1), (1, σ.2)], a)
      ∧ L.I.W 1 = [0, 1, wix L.k 0] ∧ 0 < c ∧ 0 < kd ∧ 0 < kn
      ∧ (∀ s ∈ S, R.getD s.1.val 0 + C.getD s.2.val 0 ≤ 6 * e s.1 s.2 - c * sum6 (g s.1 s.2))
      ∧ 6 * c * kn ≤ kd * sum6 (fun i => R.getD i.val 0 + C.getD i.val 0)
      ∧ check (L.I.withRow (avgRow S g c e)) d (descs (L.I.withRow (avgRow S g c e))) L.cuts lrat
          = true := by
  unfold checkCertAvg at h
  split at h
  · rename_i L _
    split at h
    · rename_i r _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, -⟩, -⟩, h8⟩, h9⟩, hkn⟩, h10⟩, h11⟩, h12⟩ := h
      exact ⟨L, fun x y => rowAt r 0 [x, y], h1, h2, h3, h4, h5, h6, h7, h8, h9, hkn, h10, h11, h12⟩
    · cases h
  · cases h

/-- The checker of an averaging instance tests `κ = kn/kd > 0` (REF_50 F3: `κ > 0` is a side
condition of `core_of_Pprime_Qdet` for every triple of `𝒢*`). -/
theorem kappa_pos_of_checkCertAvg {json lrat : String} {S : List (Col × Col)} {H : List TableHyp}
    {σ : Col × Col} {a : Col} {g : Col → Col → Col → Int} {kn kd c : Int} {R C : List Int} {d : ℕ}
    (h : checkCertAvg json lrat S H σ a g kn kd c R C d = true) : (0 : ℚ) < (kn : ℚ) / kd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hkd, hkn, -⟩ := checkCertAvg_spec h
  have hkd' : (0 : ℚ) < kd := by exact_mod_cast hkd
  have hkn' : (0 : ℚ) < kn := by exact_mod_cast hkn
  exact div_pos hkn' hkd'

/-- **Averaging certificates** (paper Theorem 6.2 / TOP_v2 Proposition A.8, the step that uses
the six instances).  Suppose `checkCertAvg` accepts, for every colour `a`, an instance `I_a` with
support `S`, hypotheses `H`, the ordinary coverage node `n* = cov(root, σ, a)` and the averaging
row for `(g, kn/kd)` on `n*` as its only mixed row.  Let `J` be a rainbow-free `d`-covering family
of balanced words on a probability space with a pair of record `(u, v)` whose table has support
`S` and satisfies `H`.  Then no word `w ∈ J` satisfies
`G^g_(u,v)(w) ≤ Ḡ^g_(u,v) + (kn/kd) λ`. -/
theorem no_avg_word_of_checkCertAvg {jsons lrats : Col → String} {S : List (Col × Col)}
    {H : List TableHyp} {σ : Col × Col} {g : Col → Col → Col → Int} {kn kd c : Int}
    {R C : List Int} {d : ℕ}
    (h : ∀ a : Col, checkCertAvg (jsons a) (lrats a) S H σ a g kn kd c R C d = true)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
    (hcov : Covering μ d J) (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v)
    (w : Ω → Fin 6) (hw : w ∈ J)
    (havg : avgG μ (g2 g) ![u, v] w
      ≤ avgGBar μ (g2 g) ![u, v] + (((kn : ℚ) / kd : ℚ) : ℝ) * (1 / 6)) : False := by
  obtain ⟨-, -, -, -, -, hσ, -⟩ := checkCertAvg_spec (h 0)
  have hD : 0 < table μ u v σ.1 σ.2 := (hS _ _).mpr hσ
  obtain ⟨a, ha⟩ := exists_mass3_pos (w := w) hD
  obtain ⟨L, e, hSeq, hPeq, hnd, -, hh, hdef, hW1, hc, hkd, -, hRC, hk, hchk⟩ :=
    checkCertAvg_spec (h a)
  have hleg : (L.I.withRow (avgRow S g c e)).legal d = true := by
    simp only [check, Bool.and_eq_true] at hchk
    exact hchk.1.1.1
  obtain ⟨wdef, hwdef, hbc⟩ : ∃ wdef, L.I.defs[0]? = some wdef
      ∧ (wdef.base, wdef.col) = ([((0 : Wd L.k), σ.1), (1, σ.2)], a) := by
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
  let wd0 : Wd L.k → Ω → Fin 6 := fun x => if x = 0 then u else if x = 1 then v else w
  have h00 : wd0 0 = u := by simp [wd0]
  have h01 : wd0 1 = v := by
    have : (1 : Wd L.k) ≠ 0 := by simp
    simp [wd0, this]
  have h02 : wd0 (wix L.k 0) = w := by simp [wd0, hx0, hx1]
  obtain ⟨wd, hmem, h0, h1, hfix, hcover⟩ :=
    exists_config_from (μ := μ) (J := J) (u := u) (v := v)
      (I := L.I.withRow (avgRow S g c e)) hleg hcov 1 wd0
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
        have : cls wd0 (wdef.cov 0) = {x | u x = σ.1 ∧ v x = σ.2 ∧ w x = a} := by
          ext x
          simp [cls, WordDef.cov, hbc.1, hbc.2, h00, h01, h02]
        rw [Present, this]
        exact ha)
  have h2 : wd (wix L.k 0) = w := by rw [hfix 0 (by omega)]; exact h02
  have hW0 : (L.I.withRow (avgRow S g c e)).W 0 = [0, 1] := Inst.legal_root hleg
  refine check_sound_ctx hchk (wd := wd)
    { bal := hbal, rf := hrf, record := hrec,
      supp := fun a b hab => by
        show (a, b) ∈ L.I.S
        rw [hSeq]
        exact (hS a b).mp hab,
      pos := fun a b hab => by
        have hab' : (a, b) ∈ L.I.pos := hab
        rw [hPeq] at hab'
        exact (hS a b).mpr hab',
      mem := hmem, w0 := h0, w1 := h1, cover := hcover,
      hyp := hyps_hold hleg (show (L.I.withRow (avgRow S g c e)).hyps.toList = _ from hh) hH
        wd h0 h1,
      mrow := fun i r hr => ?_ }
  have hr' : r = avgRow S g c e := by
    have hmem' : r ∈ (L.I.withRow (avgRow S g c e)).mrows.toList := by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hr
    simpa [Inst.withRow] using hmem'
  rw [hr']
  unfold RowHolds
  rw [rowVal_avgRow (μ := μ) (u := u) (v := v) (w := w) _ wd S g c e hW0
    (show (L.I.withRow (avgRow S g c e)).W 1 = _ from hW1) h0 h1 h2]
  have := avgRow_holds (μ := μ) (u := u) (v := v) (w := w) (S := S) (g := g) (e := e)
    (hbal _ hrec.1) (hbal _ hrec.2.1) (fun a b => (hS a b).mp) hnd hc hkd hRC hk havg
  simpa [avgRow] using this

/-- The same for a family that is averaging for a set of triples that contains
`(2, g, kn/kd)` (TOP_v2 Proposition A.8, step (e) with `ρ = id`, `P = (u, v)`). -/
theorem no_record_of_checkCertAvg {jsons lrats : Col → String} {S : List (Col × Col)}
    {H : List TableHyp} {σ : Col × Col} {g : Col → Col → Col → Int} {kn kd c : Int}
    {R C : List Int} {d : ℕ}
    (h : ∀ a : Col, checkCertAvg (jsons a) (lrats a) S H σ a g kn kd c R C d = true)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
    (hcov : Covering μ d J) (𝒢 : Set AvgTriple) (havg : Averaging μ 𝒢 J)
    (h𝒢 : (⟨2, g2 g, (kn : ℚ) / kd⟩ : AvgTriple) ∈ 𝒢)
    (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v) : False := by
  obtain ⟨w, hw, hle⟩ := havg _ h𝒢 ![u, v] (fun i => by
    fin_cases i
    · exact hrec.1
    · exact hrec.2.1)
  exact no_avg_word_of_checkCertAvg h μ J hbal hrf hcov u v hrec hS hH w hw hle

end Erdos811.Engine
