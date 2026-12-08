/-
Proposition 8.3 (paper `rainbow_c6.tex`, `prop:cube-sound`): a configuration of the hypotheses of the
cube of `Q` gives a satisfying assignment of every clause that the builder `build` (`Clauses.lean`)
produces.  Hence `noConfig_of_checkCube : checkCube cd ds lrat = true → NoConfig cd`.

The configuration (`exists_good`): words `W 0 = u`, `W 1 = v`; `W (2 + k)` a witness of non-splitness for
the `k`-th witness class (it exists for every 3-set, because `J` is not split: take `R = u⁻¹(B)`); the
coverage words `W (covIdx cd x c)` of the named row `x` (Remark 3.4); all other indices `u`.  The named row
`x` is a point of the class `E_x` (the type `(a, b, c₁, …, c_r)` of `(u, v, t_{x,c₁}, …, t_{x,c_r})`,
of positive mass) outside the null set `N` of rows at which some pair of words `W i, W j` has an absent
cell or some triple `(u, v, W w)` an absent type ("atom lemma": `N` is a countable union of null sets;
it replaces the positive atom of the finite partition of the paper).  Every variable is given the truth
value of the statement it stands for (`val`), and `sound_of_good` checks each clause family.
-/
import Mathlib
import Erdos811.Pprime.Reduction

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Pp

/-! ### What the variables mean -/

theorem col_eq {n : ℕ} {a : Fin 6} (h : n % 6 = a.val) : col n = a := Fin.ext (by simp [col, h])

theorem col_val (a : Fin 6) : col a.val = a := col_eq (Nat.mod_eq_of_lt a.isLt)

/-- The colours of a named row's cell other than its two colours. -/
def colsOut (ab : Fin 6 × Fin 6) : List (Fin 6) := allCols.filter fun c => c ≠ ab.1 ∧ c ≠ ab.2

theorem colsOut_length : ∀ ab : Fin 6 × Fin 6, (colsOut ab).length ≤ 5 := by decide

theorem mem_colsOut {ab : Fin 6 × Fin 6} {c : Fin 6} : c ∈ colsOut ab ↔ c ≠ ab.1 ∧ c ≠ ab.2 := by
  simp [colsOut, mem_allCols]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The statement that the 0-based variable `n` stands for, for the words `W` and the named rows `pt`. -/
def val (μ : Measure Ω) (W : ℕ → Ω → Fin 6) (pt : ℕ → Ω) (n : ℕ) : Prop :=
  if n % 4 = 0 then
    0 < table μ (W (n / 4 / 36 / 128)) (W (n / 4 / 36 % 128)) (col (n / 4 / 6)) (col (n / 4))
  else if n % 4 = 1 then W (n / 4 / 6 % 128) (pt (n / 4 / 6 / 128)) = col (n / 4)
  else if n % 4 = 2 then
    0 < μ.real {y | W 0 y = col (n / 4 / 36) ∧ W 1 y = col (n / 4 / 6) ∧ W (n / 4 / 216) y = col (n / 4)}
  else
    ∀ a b, 0 < table μ (W (n / 4 / 20 / 128)) (W (n / 4 / 20 % 128)) a b → inMask (n / 4 % 20) a b = true

open Classical in
/-- The assignment: every variable gets the truth value of its statement. -/
noncomputable def asg (μ : Measure Ω) (W : ℕ → Ω → Fin 6) (pt : ℕ → Ω) (n : ℕ) : Bool :=
  decide (val μ W pt n)

variable {W : ℕ → Ω → Fin 6} {pt : ℕ → Ω}

theorem val_qn {i j : ℕ} (hi : i < 128) (hj : j < 128) (a b : Fin 6) :
    val μ W pt (qn i j a b) ↔ 0 < table μ (W i) (W j) a b := by
  have ha := a.isLt
  have hb := b.isLt
  unfold qn
  split
  · have h0 : (4 * ((i * 128 + j) * 36 + a.val * 6 + b.val) % 4 = 0) = True := eq_true (by omega)
    have h1 : 4 * ((i * 128 + j) * 36 + a.val * 6 + b.val) / 4 / 36 / 128 = i := by omega
    have h2 : 4 * ((i * 128 + j) * 36 + a.val * 6 + b.val) / 4 / 36 % 128 = j := by omega
    have h3 : col (4 * ((i * 128 + j) * 36 + a.val * 6 + b.val) / 4 / 6) = a := col_eq (by omega)
    have h4 : col (4 * ((i * 128 + j) * 36 + a.val * 6 + b.val) / 4) = b := col_eq (by omega)
    simp only [val, h0, ite_true, h1, h2, h3, h4]
  · have h0 : (4 * ((j * 128 + i) * 36 + b.val * 6 + a.val) % 4 = 0) = True := eq_true (by omega)
    have h1 : 4 * ((j * 128 + i) * 36 + b.val * 6 + a.val) / 4 / 36 / 128 = j := by omega
    have h2 : 4 * ((j * 128 + i) * 36 + b.val * 6 + a.val) / 4 / 36 % 128 = i := by omega
    have h3 : col (4 * ((j * 128 + i) * 36 + b.val * 6 + a.val) / 4 / 6) = b := col_eq (by omega)
    have h4 : col (4 * ((j * 128 + i) * 36 + b.val * 6 + a.val) / 4) = a := col_eq (by omega)
    simp only [val, h0, ite_true, h1, h2, h3, h4]
    rw [table_comm]

theorem val_rn {x i : ℕ} (hi : i < 128) (c : Fin 6) : val μ W pt (rn x i c) ↔ W i (pt x) = c := by
  have hc := c.isLt
  unfold rn
  have h0 : ((1 + 4 * ((x * 128 + i) * 6 + c.val)) % 4 = 0) = False := eq_false (by omega)
  have h0' : ((1 + 4 * ((x * 128 + i) * 6 + c.val)) % 4 = 1) = True := eq_true (by omega)
  have h1 : (1 + 4 * ((x * 128 + i) * 6 + c.val)) / 4 / 6 % 128 = i := by omega
  have h2 : (1 + 4 * ((x * 128 + i) * 6 + c.val)) / 4 / 6 / 128 = x := by omega
  have h3 : col ((1 + 4 * ((x * 128 + i) * 6 + c.val)) / 4) = c := col_eq (by omega)
  simp only [val, h0, h0', ite_true, ite_false, h1, h2, h3]

theorem val_tn (w : ℕ) (a b c : Fin 6) :
    val μ W pt (tn w a b c) ↔ 0 < μ.real {y | W 0 y = a ∧ W 1 y = b ∧ W w y = c} := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold tn
  have h0 : ((2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)) % 4 = 0) = False :=
    eq_false (by omega)
  have h0' : ((2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)) % 4 = 1) = False :=
    eq_false (by omega)
  have h0'' : ((2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)) % 4 = 2) = True :=
    eq_true (by omega)
  have h1 : (2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)) / 4 / 216 = w := by omega
  have h2 : col ((2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)) / 4 / 36) = a := col_eq (by omega)
  have h3 : col ((2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)) / 4 / 6) = b := col_eq (by omega)
  have h4 : col ((2 + 4 * (w * 216 + a.val * 36 + b.val * 6 + c.val)) / 4) = c := col_eq (by omega)
  simp only [val, h0, h0', h0'', ite_true, ite_false, h1, h2, h3, h4]

theorem val_en {i j s : ℕ} (_hi : i < 128) (hj : j < 128) (hs : s < 20) :
    val μ W pt (en i j s) ↔ ∀ a b, 0 < table μ (W i) (W j) a b → inMask s a b = true := by
  unfold en
  have h0 : ((3 + 4 * ((i * 128 + j) * 20 + s)) % 4 = 0) = False := eq_false (by omega)
  have h0' : ((3 + 4 * ((i * 128 + j) * 20 + s)) % 4 = 1) = False := eq_false (by omega)
  have h0'' : ((3 + 4 * ((i * 128 + j) * 20 + s)) % 4 = 2) = False := eq_false (by omega)
  have h1 : (3 + 4 * ((i * 128 + j) * 20 + s)) / 4 / 20 / 128 = i := by omega
  have h2 : (3 + 4 * ((i * 128 + j) * 20 + s)) / 4 / 20 % 128 = j := by omega
  have h3 : (3 + 4 * ((i * 128 + j) * 20 + s)) / 4 % 20 = s := by omega
  simp only [val, h0, h0', h0'', ite_false, h1, h2, h3]

/-! ### Literals and clauses -/

/-- The clause `cl` is satisfied by `a`. -/
def Sat (a : ℕ → Bool) (cl : List Int) : Prop := ∃ i ∈ cl, litTrue a i = true

theorem litTrue_pos (a : ℕ → Bool) (n : ℕ) : litTrue a (pos n) = a n := by
  have h1 : ((n + 1 : ℕ) : ℤ).natAbs - 1 = n := by rw [Int.natAbs_natCast]; omega
  have h2 : decide (0 < ((n + 1 : ℕ) : ℤ)) = true := decide_eq_true (by omega)
  unfold litTrue pos
  rw [h1, h2]
  cases a n <;> rfl

theorem litTrue_neg (a : ℕ → Bool) (n : ℕ) : litTrue a (neg n) = !a n := by
  have h1 : (-((n + 1 : ℕ) : ℤ)).natAbs - 1 = n := by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
  have h2 : decide (0 < -((n + 1 : ℕ) : ℤ)) = false := decide_eq_false (by omega)
  unfold litTrue neg
  rw [h1, h2]
  cases a n <;> rfl

theorem sat_pos {cl : List Int} {n : ℕ} (hm : pos n ∈ cl) (h : val μ W pt n) :
    Sat (asg μ W pt) cl :=
  ⟨_, hm, by rw [litTrue_pos]; simpa [asg] using h⟩

theorem sat_neg {cl : List Int} {n : ℕ} (hm : neg n ∈ cl) (h : ¬ val μ W pt n) :
    Sat (asg μ W pt) cl :=
  ⟨_, hm, by rw [litTrue_neg]; simpa [asg] using h⟩

/-! ### The configuration -/

/-- What the soundness proof needs of the words `W` and the named rows `pt`. -/
structure Good (μ : Measure Ω) (cd : CubeData) (J : Set (Ω → Fin 6)) (W : ℕ → Ω → Fin 6)
    (pt : ℕ → Ω) : Prop where
  memJ : ∀ n, W n ∈ J
  supp : ∀ a b, 0 < table μ (W 0) (W 1) a b ↔ (a, b) ∈ cd.Q
  wit : ∀ k s, cd.wits[k]? = some s → s < 10 →
    (∃ a b, inB s a ≠ inB s b ∧ 0 < table μ (W 0) (W (2 + k)) a b) ∧
    (∃ a b, inB s a = inB s b ∧ 0 < table μ (W 0) (W (2 + k)) a b)
  cell : ∀ x ab, cd.Q[x]? = some ab → W 0 (pt x) = ab.1 ∧ W 1 (pt x) = ab.2
  cov : ∀ x ab c, cd.Q[x]? = some ab → c ≠ ab.1 → c ≠ ab.2 → W (covIdx cd x c) (pt x) = c
  atom2 : ∀ x i j, 0 < table μ (W i) (W j) (W i (pt x)) (W j (pt x))
  atom3 : ∀ x w, 0 < μ.real {y | W 0 y = W 0 (pt x) ∧ W 1 y = W 1 (pt x) ∧ W w y = W w (pt x)}

section Construction

variable [IsProbabilityMeasure μ] {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6}

/-- A witness of non-splitness for the 3-set number `s` (paper §8.2: `z_B ∉ F(u⁻¹(B), B)`). -/
theorem exists_witness (hns : ¬ IsSplitFamily μ J) (hu : Measurable u) {s : ℕ} (hs : s < 10) :
    ∃ z ∈ J, (∃ a b, inB s a ≠ inB s b ∧ 0 < table μ u z a b) ∧
      (∃ a b, inB s a = inB s b ∧ 0 < table μ u z a b) := by
  by_contra hall
  apply hns
  refine ⟨u ⁻¹' ↑(Bset s), Bset s, hu (Finset.measurableSet _), card_Bset ⟨s, hs⟩, fun w hw => ?_⟩
  have hmem : ∀ c : Fin 6, c ∈ (↑(Bset s) : Set (Fin 6)) ↔ inB s c = true := by
    intro c; simp [Bset]
  by_cases h1 : ∃ a b, inB s a ≠ inB s b ∧ 0 < table μ u w a b
  · right
    have h2 : ¬ ∃ a b, inB s a = inB s b ∧ 0 < table μ u w a b := fun h2 => hall ⟨w, hw, h1, h2⟩
    have hnull := null_of_cells (μ := μ) (p := u) (q := w) (fun a b => inB s a = inB s b)
      (fun a b hab => table_eq_zero_of_not_pos fun hp => h2 ⟨a, b, hab, hp⟩)
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_) hnull
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_compl_iff, not_not, hmem] at hx
      simp only [Set.mem_ofPred_eq, hx.1, hx.2]
    · refine measure_mono_null (fun x hx => ?_) hnull
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_compl_iff, hmem, Bool.not_eq_true] at hx
      simp only [Set.mem_ofPred_eq, hx.1, hx.2]
  · left
    have hnull := null_of_cells (μ := μ) (p := u) (q := w) (fun a b => inB s a ≠ inB s b)
      (fun a b hab => table_eq_zero_of_not_pos fun hp => h1 ⟨a, b, hab, hp⟩)
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_) hnull
      simp only [Set.mem_sdiff, Set.mem_preimage, hmem, Bool.not_eq_true] at hx
      simp only [Set.mem_ofPred_eq, hx.1, hx.2]
      decide
    · refine measure_mono_null (fun x hx => ?_) hnull
      simp only [Set.mem_sdiff, Set.mem_preimage, hmem, Bool.not_eq_true] at hx
      simp only [Set.mem_ofPred_eq, hx.1, hx.2]
      decide

theorem clsL_two (u v : Ω → Fin 6) (a b : Fin 6) :
    clsL [(u, a), (v, b)] = {x | u x = a ∧ v x = b} := by
  ext x
  simp [clsL]

/-- The coverage words of a named row (Remark 3.4). -/
theorem exists_cov (cd : CubeData) (hcov : Covering μ 6 J) (hu : u ∈ J) (hv : v ∈ J)
    (hQ : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ cd.Q) (x : ℕ) :
    ∃ t : Fin 6 → Ω → Fin 6, (∀ c, t c ∈ J) ∧ ∀ ab, cd.Q[x]? = some ab →
      0 < μ.real (clsL ((colsOut ab).map (fun c => (t c, c)) ++ [(u, ab.1), (v, ab.2)])) := by
  cases h : cd.Q[x]? with
  | none => exact ⟨fun _ => u, fun _ => hu, fun ab hab => absurd hab (by simp)⟩
  | some ab =>
    have hab : ab ∈ cd.Q := List.mem_of_getElem? h
    have hpos : 0 < μ.real (clsL [(u, ab.1), (v, ab.2)]) := by
      rw [clsL_two]
      exact (hQ ab.1 ab.2).mpr hab
    obtain ⟨t, ht, htpos⟩ := cover_iter hcov hu (colsOut ab) [(u, ab.1), (v, ab.2)]
      (List.Nodup.filter _ (List.nodup_finRange 6)) (by simp; have := colsOut_length ab; omega)
      (by simp [hu, hv]) hpos
    refine ⟨t, ht, fun ab' hab' => ?_⟩
    cases hab'
    exact htpos

/-- Absent types of a triple: the rows of such types form a null set. -/
theorem null_of_types {p q r : Ω → Fin 6} (P : Fin 6 → Fin 6 → Fin 6 → Prop)
    (h : ∀ a b c, P a b c → μ.real {y | p y = a ∧ q y = b ∧ r y = c} = 0) :
    μ {x | P (p x) (q x) (r x)} = 0 := by
  classical
  have hsub : {x | P (p x) (q x) (r x)} ⊆ ⋃ a : Fin 6, ⋃ b : Fin 6, ⋃ c : Fin 6,
      (if P a b c then {y | p y = a ∧ q y = b ∧ r y = c} else ∅) := by
    intro x hx
    simp only [Set.mem_iUnion]
    refine ⟨p x, q x, r x, ?_⟩
    simp only [Set.mem_ofPred_eq] at hx
    simp [hx]
  refine measure_mono_null hsub (measure_iUnion_null fun a => measure_iUnion_null fun b =>
    measure_iUnion_null fun c => ?_)
  by_cases habc : P a b c
  · simp only [habc, ite_true]
    exact measureReal_eq_zero' (h a b c habc)
  · simp [habc]

/-- The null set of the "atom lemma". -/
def badSet (μ : Measure Ω) (W : ℕ → Ω → Fin 6) : Set Ω :=
  (⋃ i : ℕ, ⋃ j : ℕ, {x | ¬ 0 < table μ (W i) (W j) (W i x) (W j x)}) ∪
    ⋃ w : ℕ, {x | ¬ 0 < μ.real {y | W 0 y = W 0 x ∧ W 1 y = W 1 x ∧ W w y = W w x}}

theorem badSet_null (W : ℕ → Ω → Fin 6) : μ (badSet μ W) = 0 := by
  refine measure_union_null (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
    (measure_iUnion_null fun w => ?_)
  · exact null_of_cells (fun a b => ¬ 0 < table μ (W i) (W j) a b)
      fun _ _ h => table_eq_zero_of_not_pos h
  · exact null_of_types (p := W 0) (q := W 1) (r := W w)
      (fun a b c => ¬ 0 < μ.real {y | W 0 y = a ∧ W 1 y = b ∧ W w y = c})
      fun _ _ _ h => le_antisymm (not_lt.mp h) measureReal_nonneg

/-- **The configuration exists** (the first half of the proof of Proposition 8.3). -/
theorem exists_good (cd : CubeData) (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hcov : Covering μ 6 J)
    (hns : ¬ IsSplitFamily μ J) (hu : u ∈ J) (hv : v ∈ J)
    (hQ : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ cd.Q) : ∃ W pt, Good μ cd J W pt := by
  classical
  choose wit hwitJ hwit using fun (s : Fin 10) => exists_witness hns (hbal u hu).1 s.isLt
  choose covT hcovJ hcovpos using exists_cov cd hcov hu hv hQ
  let nw := cd.wits.length
  let W : ℕ → Ω → Fin 6 := fun n =>
    if n = 0 then u else if n = 1 then v
    else if n < 2 + nw then
      (if h : cd.wits.getD (n - 2) 0 < 10 then wit ⟨cd.wits.getD (n - 2) 0, h⟩ else u)
    else covT ((n - 2 - nw) / 6) (col (n - 2 - nw))
  have hW0 : W 0 = u := by simp [W]
  have hW1 : W 1 = v := by simp [W]
  have hWJ : ∀ n, W n ∈ J := by
    intro n
    simp only [W]
    split_ifs
    · exact hu
    · exact hv
    · exact hwitJ _
    · exact hu
    · exact hcovJ _ _
  have hWcov : ∀ x c, W (covIdx cd x c) = covT x c := by
    intro x c
    have hc := c.isLt
    have h1 : ¬ covIdx cd x c = 0 := by simp only [covIdx]; omega
    have h2 : ¬ covIdx cd x c = 1 := by simp only [covIdx]; omega
    have h3 : ¬ covIdx cd x c < 2 + nw := by simp only [covIdx, nw]; omega
    have h4 : (covIdx cd x c - 2 - nw) / 6 = x := by simp only [covIdx, nw]; omega
    have h5 : col (covIdx cd x c - 2 - nw) = c := col_eq (by simp only [covIdx, nw]; omega)
    simp only [W, h1, h2, h3, ite_false, h4, h5]
  -- the named rows
  have hpt : ∀ x, ∃ y, y ∉ badSet μ W ∧ ∀ ab, cd.Q[x]? = some ab →
      y ∈ clsL ((colsOut ab).map (fun c => (covT x c, c)) ++ [(u, ab.1), (v, ab.2)]) := by
    intro x
    cases h : cd.Q[x]? with
    | none =>
      obtain ⟨y, -, hy⟩ := exists_mem_not_mem_of_null (μ := μ) (E := Set.univ)
        (by simp) (badSet_null W)
      exact ⟨y, hy, fun ab hab => absurd hab (by simp)⟩
    | some ab =>
      obtain ⟨y, hyE, hy⟩ := exists_mem_not_mem_of_null (hcovpos x ab h) (badSet_null W)
      exact ⟨y, hy, fun ab' hab' => by cases hab'; exact hyE⟩
  choose pt hptN hptE using hpt
  refine ⟨W, pt, hWJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW0, hW1]; exact hQ
  · intro k s hks hs
    have hk : k < nw := by
      by_contra hk
      rw [List.getElem?_eq_none (by simp [nw] at hk ⊢; omega)] at hks
      exact absurd hks (by simp)
    have hget : cd.wits.getD k 0 = s := by simp [List.getD_eq_getElem?_getD, hks]
    have hWk : W (2 + k) = wit ⟨s, hs⟩ := by
      have h1 : ¬ 2 + k = 0 := by omega
      have h2 : ¬ 2 + k = 1 := by omega
      have h3 : 2 + k < 2 + nw := by omega
      have h4 : 2 + k - 2 = k := by omega
      simp only [W, h1, h2, h3, ite_true, ite_false, h4, hget, hs, dite_true]
    rw [hW0, hWk]
    exact hwit ⟨s, hs⟩
  · intro x ab hab
    have := hptE x ab hab
    simp only [clsL, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false, Set.mem_ofPred_eq] at this
    rw [hW0, hW1]
    exact ⟨this (u, ab.1) (Or.inr (Or.inl rfl)), this (v, ab.2) (Or.inr (Or.inr rfl))⟩
  · intro x ab c hab hc1 hc2
    have := hptE x ab hab
    simp only [clsL, List.mem_append, List.mem_map, Set.mem_ofPred_eq] at this
    rw [hWcov]
    exact this (covT x c, c) (Or.inl ⟨c, mem_colsOut.mpr ⟨hc1, hc2⟩, rfl⟩)
  · intro x i j
    have h := hptN x
    simp only [badSet, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not] at h
    exact h.1 i j
  · intro x w
    have h := hptN x
    simp only [badSet, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not] at h
    exact h.2 w

end Construction

/-! ### Soundness of the clause families

One lemma per constructor of `PDesc`: if the builder makes a clause of the descriptor, the clause is
satisfied by the assignment of a configuration. -/

section Soundness

variable [IsFiniteMeasure μ] {J : Set (Ω → Fin 6)} {cd : CubeData} {cl : List Int}

theorem set_split (p q r : Ω → Fin 6) (a b c : Fin 6) :
    {y | p y = a ∧ q y = b} ∩ r ⁻¹' {c} = {y | p y = a ∧ q y = b ∧ r y = c} := by
  ext y; simp [and_assoc]

theorem mem_map_filter {P : Fin 6 × Fin 6 → Bool} {g : Fin 6 × Fin 6 → Int} {c : Fin 6 × Fin 6}
    (hP : P c = true) : g c ∈ (allCells.filter P).map g :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_allCells c, hP⟩)

/-- (S) -/
theorem snd_S (hg : Good μ cd J W pt) {a b : ℕ} (hd : build cd (.S a b) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build, Option.some.injEq] at hd
  subst hd
  unfold sClause
  split
  · rename_i h
    refine sat_pos (List.mem_singleton_self _) ?_
    rw [val_qn (by decide) (by decide)]
    exact (hg.supp _ _).mpr (List.elem_iff.mp h)
  · rename_i h
    refine sat_neg (List.mem_singleton_self _) ?_
    rw [val_qn (by decide) (by decide)]
    exact fun h' => h (List.elem_iff.mpr ((hg.supp _ _).mp h'))

/-- (M), rows -/
theorem snd_Mr (hb : ∀ n, IsBalancedWord μ (W n)) {i j a : ℕ} (hd : build cd (.Mr i j a) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hij
    simp only [Option.some.injEq] at hd
    subst hd
    have hrow := rowsNE_suppB (hb i) (hb j)
    simp only [rowsNE, List.all_eq_true, List.any_eq_true] at hrow
    obtain ⟨b, hbm, hbt⟩ := hrow (col a) (mem_allCols _)
    refine sat_pos (List.mem_map_of_mem (f := fun b => pos (qn i j (col a) b)) hbm) ?_
    rw [val_qn hij.1 hij.2]
    exact suppB_eq_true.mp hbt
  · exact absurd hd (by simp)

/-- (M), columns -/
theorem snd_Mc (hb : ∀ n, IsBalancedWord μ (W n)) {i j a : ℕ} (hd : build cd (.Mc i j a) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hij
    simp only [Option.some.injEq] at hd
    subst hd
    have hcol := colsNE_suppB (hb i) (hb j)
    simp only [colsNE, List.all_eq_true, List.any_eq_true] at hcol
    obtain ⟨b, hbm, hbt⟩ := hcol (col a) (mem_allCols _)
    refine sat_pos (List.mem_map_of_mem (f := fun b => pos (qn i j b (col a))) hbm) ?_
    rw [val_qn hij.1 hij.2]
    exact suppB_eq_true.mp hbt
  · exact absurd hd (by simp)

/-- (H) -/
theorem snd_H (hb : ∀ n, IsBalancedWord μ (W n)) {i j mA mC x side : ℕ}
    (hd : build cd (.H i j mA mC x side) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hij
    obtain ⟨hi, hj, hpc⟩ := hij
    rw [popc_eq_card, popc_eq_card] at hpc
    have key := hall_cells (hb i) (hb j) (bitIn mA) (bitIn mC) hpc
    unfold hClause at hd
    dsimp only at hd
    by_cases hpos : 0 < table μ (W i) (W j) (col (x / 6)) (col x)
    · split at hd
      · split at hd
        · rename_i _ hcell
          simp only [Option.some.injEq] at hd
          subst hd
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hcell
          obtain ⟨a', b', ha', hb', hab'⟩ := key.mp ⟨_, _, hcell.1, hcell.2, hpos⟩
          refine sat_pos (n := qn i j a' b')
            (List.mem_cons_of_mem _ (mem_map_filter (c := (a', b')) ?_)) ?_
          · simp [ha', hb']
          · rw [val_qn hi hj]; exact hab'
        · exact absurd hd (by simp)
      · split at hd
        · rename_i _ hcell
          simp only [Option.some.injEq] at hd
          subst hd
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hcell
          obtain ⟨a', b', ha', hb', hab'⟩ := key.mpr ⟨_, _, hcell.1, hcell.2, hpos⟩
          refine sat_pos (n := qn i j a' b')
            (List.mem_cons_of_mem _ (mem_map_filter (c := (a', b')) ?_)) ?_
          · simp [ha', hb']
          · rw [val_qn hi hj]; exact hab'
        · exact absurd hd (by simp)
    · have hn : ¬ val μ W pt (qn i j (col (x / 6)) (col x)) := by rw [val_qn hi hj]; exact hpos
      split at hd
      · split at hd
        · simp only [Option.some.injEq] at hd
          subst hd
          exact sat_neg List.mem_cons_self hn
        · exact absurd hd (by simp)
      · split at hd
        · simp only [Option.some.injEq] at hd
          subst hd
          exact sat_neg List.mem_cons_self hn
        · exact absurd hd (by simp)
  · exact absurd hd (by simp)

/-- (RF) -/
theorem snd_RF (hg : Good μ cd J W pt) (hrf : RainbowFree μ J) {i j l p : ℕ}
    (hd : build cd (.RF i j l p) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hijl
    obtain ⟨hi, hj, hl⟩ := hijl
    simp only [rfCols, rfClause] at hd
    split at hd
    · rename_i hnd
      simp only [Option.some.injEq] at hd
      subst hd
      by_contra hno
      have h1 : 0 < table μ (W i) (W l) (col p) (col (p / 7776)) := by
        by_contra h
        exact hno (sat_neg (n := qn i l (col p) (col (p / 7776))) (by simp)
          (by rw [val_qn hi hl]; exact h))
      have h2 : 0 < table μ (W i) (W j) (col (p / 6)) (col (p / 36)) := by
        by_contra h
        exact hno (sat_neg (n := qn i j (col (p / 6)) (col (p / 36))) (by simp)
          (by rw [val_qn hi hj]; exact h))
      have h3 : 0 < table μ (W j) (W l) (col (p / 216)) (col (p / 1296)) := by
        by_contra h
        exact hno (sat_neg (n := qn j l (col (p / 216)) (col (p / 1296))) (by simp)
          (by rw [val_qn hj hl]; exact h))
      exact hrf _ (hg.memJ i) _ (hg.memJ j) _ (hg.memJ l) _ _ _ _ _ _ hnd ⟨h1, h2, h3⟩
    · exact absurd hd (by simp)
  · exact absurd hd (by simp)

/-- (V) -/
theorem snd_V (hg : Good μ cd J W pt) {k side : ℕ} (hd : build cd (.V k side) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build, vClause] at hd
  split at hd
  · rename_i s hks
    split at hd
    · rename_i hs
      obtain ⟨hs10, hk⟩ := hs
      obtain ⟨⟨a1, b1, h1, p1⟩, ⟨a2, b2, h2, p2⟩⟩ := hg.wit k s hks hs10
      split at hd
      · simp only [Option.some.injEq] at hd
        subst hd
        refine sat_pos (n := qn 0 (2 + k) a1 b1) (mem_map_filter (c := (a1, b1)) ?_) ?_
        · simpa using h1
        · rw [val_qn (by decide) hk]; exact p1
      · simp only [Option.some.injEq] at hd
        subst hd
        refine sat_pos (n := qn 0 (2 + k) a2 b2) (mem_map_filter (c := (a2, b2)) ?_) ?_
        · simpa using h2
        · rw [val_qn (by decide) hk]; exact p2
    · exact absurd hd (by simp)
  · exact absurd hd (by simp)

/-- (R), some colour -/
theorem snd_R1 {x i : ℕ} (hd : build cd (.R1 x i) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hxi
    simp only [Option.some.injEq] at hd
    subst hd
    refine sat_pos (List.mem_map_of_mem (f := fun c => pos (rn x i c))
      (mem_allCols (W i (pt x)))) ?_
    rw [val_rn hxi.2]
  · exact absurd hd (by simp)

/-- (R), at most one colour -/
theorem snd_R2 {x i c d : ℕ} (hd : build cd (.R2 x i c d) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hxi
    obtain ⟨-, hi, hcd⟩ := hxi
    simp only [Option.some.injEq] at hd
    subst hd
    by_cases h : W i (pt x) = col c
    · refine sat_neg (n := rn x i (col d)) (by simp) ?_
      rw [val_rn hi, h]
      exact hcd
    · exact sat_neg (n := rn x i (col c)) (by simp) (by rw [val_rn hi]; exact h)
  · exact absurd hd (by simp)

/-- (R), the colour of `u` -/
theorem snd_Ru (hg : Good μ cd J W pt) {x : ℕ} (hd : build cd (.Ru x) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i ab hab
    split at hd
    · simp only [Option.some.injEq] at hd
      subst hd
      exact sat_pos (List.mem_singleton_self _)
        (by rw [val_rn (by decide)]; exact (hg.cell x ab hab).1)
    · exact absurd hd (by simp)
  · exact absurd hd (by simp)

/-- (R), the colour of `v` -/
theorem snd_Rv (hg : Good μ cd J W pt) {x : ℕ} (hd : build cd (.Rv x) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i ab hab
    split at hd
    · simp only [Option.some.injEq] at hd
      subst hd
      exact sat_pos (List.mem_singleton_self _)
        (by rw [val_rn (by decide)]; exact (hg.cell x ab hab).2)
    · exact absurd hd (by simp)
  · exact absurd hd (by simp)

/-- (R), the cells at a named row -/
theorem snd_Rq (hg : Good μ cd J W pt) {x i j c d : ℕ} (hd : build cd (.Rq x i j c d) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hxij
    obtain ⟨-, hi, hj⟩ := hxij
    simp only [Option.some.injEq] at hd
    subst hd
    by_cases h1 : W i (pt x) = col c
    · by_cases h2 : W j (pt x) = col d
      · refine sat_pos (n := qn i j (col c) (col d)) (by simp) ?_
        rw [val_qn hi hj, ← h1, ← h2]
        exact hg.atom2 x i j
      · exact sat_neg (n := rn x j (col d)) (by simp) (by rw [val_rn hj]; exact h2)
    · exact sat_neg (n := rn x i (col c)) (by simp) (by rw [val_rn hi]; exact h1)
  · exact absurd hd (by simp)

/-- (C) -/
theorem snd_C (hg : Good μ cd J W pt) {x c : ℕ} (hd : build cd (.C x c) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i ab hab
    split at hd
    · rename_i hc
      obtain ⟨-, hc1, hc2, hlt⟩ := hc
      simp only [Option.some.injEq] at hd
      subst hd
      exact sat_pos (List.mem_singleton_self _)
        (by rw [val_rn hlt]; exact hg.cov x ab _ hab hc1 hc2)
    · exact absurd hd (by simp)
  · exact absurd hd (by simp)

/-- (T), projections -/
theorem snd_Tp {w a b c k : ℕ} (hd : build cd (.Tp w a b c k) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hw
    have hτ : ∀ {cl' : List Int}, neg (tn w (col a) (col b) (col c)) ∈ cl' →
        (0 < μ.real {y | W 0 y = col a ∧ W 1 y = col b ∧ W w y = col c} →
          Sat (asg μ W pt) cl') → Sat (asg μ W pt) cl' := by
      intro cl' hm h
      by_cases hp : 0 < μ.real {y | W 0 y = col a ∧ W 1 y = col b ∧ W w y = col c}
      · exact h hp
      · exact sat_neg hm (by rw [val_tn]; exact hp)
    split at hd
    · simp only [Option.some.injEq] at hd
      subst hd
      refine hτ (by simp) fun hp => sat_pos (n := qn 0 1 (col a) (col b)) (by simp) ?_
      rw [val_qn (by decide) (by decide)]
      exact lt_of_lt_of_le hp (measureReal_mono fun y hy => ⟨hy.1, hy.2.1⟩)
    · split at hd
      · simp only [Option.some.injEq] at hd
        subst hd
        refine hτ (by simp) fun hp => sat_pos (n := qn 0 w (col a) (col c)) (by simp) ?_
        rw [val_qn (by decide) hw]
        exact lt_of_lt_of_le hp (measureReal_mono fun y hy => ⟨hy.1, hy.2.2⟩)
      · simp only [Option.some.injEq] at hd
        subst hd
        refine hτ (by simp) fun hp => sat_pos (n := qn 1 w (col b) (col c)) (by simp) ?_
        rw [val_qn (by decide) hw]
        exact lt_of_lt_of_le hp (measureReal_mono fun y hy => ⟨hy.2.1, hy.2.2⟩)
  · exact absurd hd (by simp)

/-- (T), extensions -/
theorem snd_Tx (hm : ∀ n, Measurable (W n)) {w a b k : ℕ} (hd : build cd (.Tx w a b k) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hw
    split at hd
    · simp only [Option.some.injEq] at hd
      subst hd
      by_cases hp : 0 < table μ (W 0) (W 1) (col a) (col b)
      · obtain ⟨c, hc⟩ := exists_pos_inter_word (measurableSet_cell (hm 0) (hm 1) _ _) (hm w) hp
        rw [set_split] at hc
        exact sat_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem
          (f := fun c => pos (tn w (col a) (col b) c)) (mem_allCols c))) (by rw [val_tn]; exact hc)
      · exact sat_neg List.mem_cons_self (by rw [val_qn (by decide) (by decide)]; exact hp)
    · split at hd
      · simp only [Option.some.injEq] at hd
        subst hd
        by_cases hp : 0 < table μ (W 0) (W w) (col a) (col b)
        · obtain ⟨c, hc⟩ := exists_pos_inter_word (measurableSet_cell (hm 0) (hm w) _ _) (hm 1) hp
          have : {y | W 0 y = col a ∧ W w y = col b} ∩ W 1 ⁻¹' {c} =
              {y | W 0 y = col a ∧ W 1 y = c ∧ W w y = col b} := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            tauto
          rw [this] at hc
          exact sat_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem
            (f := fun c => pos (tn w (col a) c (col b))) (mem_allCols c))) (by rw [val_tn]; exact hc)
        · exact sat_neg List.mem_cons_self (by rw [val_qn (by decide) hw]; exact hp)
      · simp only [Option.some.injEq] at hd
        subst hd
        by_cases hp : 0 < table μ (W 1) (W w) (col a) (col b)
        · obtain ⟨c, hc⟩ := exists_pos_inter_word (measurableSet_cell (hm 1) (hm w) _ _) (hm 0) hp
          have : {y | W 1 y = col a ∧ W w y = col b} ∩ W 0 ⁻¹' {c} =
              {y | W 0 y = c ∧ W 1 y = col a ∧ W w y = col b} := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            tauto
          rw [this] at hc
          exact sat_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem
            (f := fun c => pos (tn w c (col a) (col b))) (mem_allCols c))) (by rw [val_tn]; exact hc)
        · exact sat_neg List.mem_cons_self (by rw [val_qn (by decide) hw]; exact hp)
  · exact absurd hd (by simp)

/-- (T), named rows -/
theorem snd_Tr (hg : Good μ cd J W pt) {x w c : ℕ} (hd : build cd (.Tr x w c) = some cl) :
    Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i ab hab
    split at hd
    · rename_i hxw
      simp only [Option.some.injEq] at hd
      subst hd
      by_cases h : W w (pt x) = col c
      · refine sat_pos (n := tn w ab.1 ab.2 (col c)) (by simp) ?_
        rw [val_tn]
        have := hg.atom3 x w
        rw [(hg.cell x ab hab).1, (hg.cell x ab hab).2, h] at this
        exact this
      · exact sat_neg (n := rn x w (col c)) (by simp) (by rw [val_rn hxw.2]; exact h)
    · exact absurd hd (by simp)
  · exact absurd hd (by simp)

/-- (SC), mask selectors -/
theorem snd_Es {i j s a b : ℕ} (hd : build cd (.Es i j s a b) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hc
    obtain ⟨hi, hj, hs, hm⟩ := hc
    simp only [Option.some.injEq] at hd
    subst hd
    by_cases he : val μ W pt (en i j s)
    · refine sat_neg (n := qn i j (col a) (col b)) (by simp) ?_
      rw [val_qn hi hj]
      rw [val_en hi hj hs] at he
      intro hp
      rw [he _ _ hp] at hm
      exact absurd hm (by simp)
    · exact sat_neg (n := en i j s) (by simp) he
  · exact absurd hd (by simp)

/-- (SC), every pair is sc -/
theorem snd_Ea (hg : Good μ cd J W pt) (hsc : ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q) {i j : ℕ}
    (hd : build cd (.Ea i j) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hij
    simp only [Option.some.injEq] at hd
    subst hd
    obtain ⟨m, hm, hmask⟩ := isSC_iff_mask.mp (hsc _ (hg.memJ i) _ (hg.memJ j))
    refine sat_pos (List.mem_map_of_mem (f := fun s => pos (en i j s)) (List.mem_range.mpr hm)) ?_
    rw [val_en hij.1 hij.2 hm]
    exact hmask
  · exact absurd hd (by simp)

/-- (SC), case (ii): every pair has two common splits -/
theorem snd_Et (hg : Good μ cd J W pt) (htwo : cd.two = true → ∀ p ∈ J, ∀ q ∈ J, TwoSplits μ p q)
    {i j t : ℕ} (hd : build cd (.Et i j t) = some cl) : Sat (asg μ W pt) cl := by
  simp only [build] at hd
  split at hd
  · rename_i hc
    obtain ⟨h2, hi, hj⟩ := hc
    simp only [Option.some.injEq] at hd
    subst hd
    obtain ⟨s, hs, hst, hmask⟩ := twoSplits_clause (htwo h2 _ (hg.memJ i) _ (hg.memJ j)) t
    refine sat_pos (List.mem_map_of_mem (f := fun s => pos (en i j s))
      (List.mem_filter.mpr ⟨List.mem_range.mpr hs, by simpa using hst⟩)) ?_
    rw [val_en hi hj hs]
    exact hmask
  · exact absurd hd (by simp)

/-- **Proposition 8.3** (`prop:cube-sound`): every clause of the cube holds for the configuration. -/
theorem sound_of_good (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
    (hsc : ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q)
    (htwo : cd.two = true → ∀ p ∈ J, ∀ q ∈ J, TwoSplits μ p q) (hg : Good μ cd J W pt) :
    ∀ d cl, build cd d = some cl → Sat (asg μ W pt) cl := by
  have hb : ∀ n, IsBalancedWord μ (W n) := fun n => hbal _ (hg.memJ n)
  have hm : ∀ n, Measurable (W n) := fun n => (hb n).1
  intro d cl hd
  cases d with
  | S a b => exact snd_S hg hd
  | Mr i j a => exact snd_Mr hb hd
  | Mc i j a => exact snd_Mc hb hd
  | H i j mA mC x side => exact snd_H hb hd
  | RF i j l p => exact snd_RF hg hrf hd
  | V k side => exact snd_V hg hd
  | R1 x i => exact snd_R1 hd
  | R2 x i c d => exact snd_R2 hd
  | Ru x => exact snd_Ru hg hd
  | Rv x => exact snd_Rv hg hd
  | Rq x i j c d => exact snd_Rq hg hd
  | C x c => exact snd_C hg hd
  | Tp w a b c k => exact snd_Tp hd
  | Tx w a b k => exact snd_Tx hm hd
  | Tr x w c => exact snd_Tr hg hd
  | Es i j s a b => exact snd_Es hd
  | Ea i j => exact snd_Ea hg hsc hd
  | Et i j t => exact snd_Et hg htwo hd

end Soundness

/-- **The checker is sound**: an accepted certificate excludes every configuration of the cube. -/
theorem noConfig_of_checkCube {cd : CubeData} {ds : List PDesc} {lrat : String}
    (h : checkCube cd ds lrat = true) : NoConfig cd := by
  intro Ω _ μ _ J hbal hrf hcov hsc hns u hu v hv hQ htwo
  obtain ⟨W, pt, hg⟩ := exists_good cd hbal hcov hns hu hv hQ
  have hunsat := dimacsUnsat_of_verifyCert _ _ h
  obtain ⟨cl, hcl, hfalse⟩ := hunsat (asg μ W pt)
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hcl
  obtain ⟨i, hi, hti⟩ := sound_of_good hbal hrf hsc htwo hg d cl hd
  rw [hfalse i hi] at hti
  exact absurd hti (by simp)

end Erdos811.Pp
