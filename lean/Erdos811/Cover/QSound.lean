/-
Covers by regions with quantities (lane L-LEAN-QR), soundness of `qcoverOk`
(`Erdos811/Cover/QCheck.lean`).

* `Good m D`: `D ≥ 0`, support the mask `m`, all line sums `λ = 1/6` (the table of a pair of
  balanced words with that support, `good_table`).
* `hcert_holds`: a valid hypothesis certificate gives the hypothesis on such a table (from
  `Q[a] ≥ Q[b]` if `c > 0`); `scert_lt`: a valid strict certificate gives `Q[b] < Q[a]`.
  Both rest on `cert_identity`: `d · h(D) = ∑ resid · D + c · (Q[a](D) - Q[b](D)) + (∑ μ + ∑ ν) λ`.
* `exists_sorted`: the indices of `Q` sorted by value, an element of `permsF`.
* `qv_qmap`: `Q[a](D ∘ γ) = Q[mp a](D)` for `mp = qmap Q γ`.
* `Excluded.of_qcoverOk` (**the cover lemma with quantities**): if `qcoverOk m Q St regs` and every
  region of `regs` is excluded, then `𝒟(S)` is excluded.
-/
import Erdos811.Cover.QCheck
import Erdos811.Cover.Sound

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Cover

open Erdos811.Engine Erdos811.Census Erdos811.RowDich

/-- The value of a quantity on a table. -/
def qv (q : Quant) (D : Table) : ℝ := ∑ t : Col × Col, (coefAt q id t : ℝ) * D t.1 t.2

/-- A table with support the mask `m`, nonnegative, with all line sums `λ = 1/6`. -/
structure Good (m : Nat) (D : Table) : Prop where
  nonneg : ∀ a b, 0 ≤ D a b
  supp : tsupp D = maskSet m
  row : ∀ a, ∑ b, D a b = 1 / 6
  col : ∀ b, ∑ a, D a b = 1 / 6

theorem inMask_iff {m : Nat} {t : Col × Col} : inMask m t = true ↔ t ∈ maskSet m := by
  simp [inMask, mem_maskSet, idx]

theorem Good.pos {m : Nat} {D : Table} (hD : Good m D) {t : Col × Col} (ht : inMask m t = true) :
    0 < D t.1 t.2 := by
  have : t ∈ tsupp D := by rw [hD.supp]; exact inMask_iff.mp ht
  exact mem_tsupp.mp this

theorem Good.zero {m : Nat} {D : Table} (hD : Good m D) {t : Col × Col} (ht : inMask m t = false) :
    D t.1 t.2 = 0 := by
  have h1 : t ∉ tsupp D := by
    rw [hD.supp]; intro h; rw [← inMask_iff] at h; rw [h] at ht; cases ht
  have : ¬ 0 < D t.1 t.2 := fun h => h1 (mem_tsupp.mpr h)
  exact le_antisymm (not_lt.mp this) (hD.nonneg _ _)

theorem sum_getD_six (l : List Int) (hl : l.length = 6) :
    ∑ a : Fin 6, (l.getD a.val 0 : ℝ) = (l.sum : ℝ) := by
  match l, hl with
  | [x0, x1, x2, x3, x4, x5], _ =>
    simp only [Fin.sum_univ_six, List.sum_cons, List.sum_nil]
    push_cast
    simp
    ring

theorem sum_rowmul {m : Nat} {D : Table} (hD : Good m D) (mu : List Int) (hl : mu.length = 6) :
    ∑ t : Col × Col, (mu.getD t.1.val 0 : ℝ) * D t.1 t.2 = (mu.sum : ℝ) / 6 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hD.row]
  rw [← Finset.sum_mul, sum_getD_six mu hl]
  ring

theorem sum_colmul {m : Nat} {D : Table} (hD : Good m D) (nu : List Int) (hl : nu.length = 6) :
    ∑ t : Col × Col, (nu.getD t.2.val 0 : ℝ) * D t.1 t.2 = (nu.sum : ℝ) / 6 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hD.col]
  rw [← Finset.sum_mul, sum_getD_six nu hl]
  ring

/-- The identity behind the certificates. -/
theorem cert_identity {m : Nat} {D : Table} (hD : Good m D) (h q₁ q₂ : Quant) (d c : Int)
    (mu nu : List Int) (hmu : mu.length = 6) (hnu : nu.length = 6) :
    (d : ℝ) * ∑ t : Col × Col, (coefAt h id t : ℝ) * D t.1 t.2
      = ∑ t : Col × Col, (resid h d c q₁ q₂ mu nu t : ℝ) * D t.1 t.2
        + c * (qv q₁ D - qv q₂ D) + ((mu.sum : ℝ) + nu.sum) / 6 := by
  have key : ∀ t : Col × Col, (d : ℝ) * ((coefAt h id t : ℝ) * D t.1 t.2)
      = (resid h d c q₁ q₂ mu nu t : ℝ) * D t.1 t.2
        + c * ((coefAt q₁ id t : ℝ) * D t.1 t.2 - (coefAt q₂ id t : ℝ) * D t.1 t.2)
        + ((mu.getD t.1.val 0 : ℝ) * D t.1 t.2 + (nu.getD t.2.val 0 : ℝ) * D t.1 t.2) := by
    intro t
    simp only [resid]
    push_cast
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun t _ => key t, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_rowmul hD mu hmu, sum_colmul hD nu hnu]
  simp only [qv]
  ring

theorem resid_sum_nonneg {m : Nat} {D : Table} (hD : Good m D) {r : Col × Col → Int}
    (hr : allCells.all (fun t => !inMask m t || decide (0 ≤ r t)) = true) :
    0 ≤ ∑ t : Col × Col, (r t : ℝ) * D t.1 t.2 := by
  refine Finset.sum_nonneg fun t _ => ?_
  have := List.all_eq_true.mp hr t (mem_allCells t)
  cases hm : inMask m t
  · rw [hD.zero hm]; simp
  · simp only [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact mul_nonneg (by exact_mod_cast this) (hD.nonneg _ _)

/-- **A valid hypothesis certificate gives the hypothesis.** -/
theorem hcert_holds {m : Nat} {D : Table} (hD : Good m D) {Q : List Quant} {h : TableHyp}
    {z : HCert} (hz : hcertOk m Q h z = true)
    (hab : z.c = 0 ∨ qv (Q.getD z.b []) D ≤ qv (Q.getD z.a []) D) : HoldsT h D := by
  simp only [hcertOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨hd, hc⟩, hmu⟩, hnu⟩, -⟩, hres⟩, hk⟩ := hz
  rw [holdsT_iff_coef]
  have hid := cert_identity hD h.1 (Q.getD z.a []) (Q.getD z.b []) z.d z.c z.mu z.nu hmu hnu
  have hR := resid_sum_nonneg hD hres
  have hC : 0 ≤ (z.c : ℝ) * (qv (Q.getD z.a []) D - qv (Q.getD z.b []) D) := by
    rcases hab with h0 | hle
    · simp [h0]
    · exact mul_nonneg (by exact_mod_cast hc) (by linarith)
  have hk' : ((z.d * h.2 : Int) : ℝ) ≤ ((z.mu.sum + z.nu.sum : Int) : ℝ) := by exact_mod_cast hk
  simp only [Int.cast_add, Int.cast_mul] at hk'
  have hd' : (0 : ℝ) < z.d := by exact_mod_cast hd
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  have : (z.d : ℝ) * (h.2 : ℝ) ≤ (z.d : ℝ) * (6 * ∑ t : Col × Col, (coefAt h.1 id t : ℝ) * D t.1 t.2) := by
    nlinarith
  have := le_of_mul_le_mul_left this hd'
  linarith

/-- **A valid strict certificate gives the strict relation.** -/
theorem scert_lt {m : Nat} {D : Table} (hD : Good m D) {Q : List Quant} {z : SCert}
    (hz : scertOk m Q z = true) : qv (Q.getD z.b []) D < qv (Q.getD z.a []) D := by
  simp only [scertOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true] at hz
  obtain ⟨⟨⟨⟨⟨⟨hd, hmu⟩, hnu⟩, -⟩, -⟩, hres⟩, hpos⟩ := hz
  have hid := cert_identity hD [] (Q.getD z.a []) (Q.getD z.b []) 0 (-z.d) z.mu z.nu hmu hnu
  simp only [coefAt, List.map_nil, List.sum_nil, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    mul_zero] at hid
  have hR := resid_sum_nonneg hD hres
  have hd' : (0 : ℝ) < z.d := by exact_mod_cast hd
  have hpos' : 0 < ∑ t : Col × Col, (resid [] 0 (-z.d) (Q.getD z.a []) (Q.getD z.b []) z.mu z.nu t : ℝ)
      * D t.1 t.2 + ((z.mu.sum : ℝ) + z.nu.sum) / 6 := by
    rcases hpos with hs | ⟨hs, t, -, htm, ht⟩
    · have : (0 : ℝ) < Int.cast (R := ℝ) (z.mu.sum + z.nu.sum) := Int.cast_pos.mpr hs
      rw [Int.cast_add] at this
      linarith
    · have hs' : (0 : ℝ) ≤ Int.cast (R := ℝ) (z.mu.sum + z.nu.sum) := Int.cast_nonneg_iff.mpr hs
      rw [Int.cast_add] at hs'
      have hle : (resid [] 0 (-z.d) (Q.getD z.a []) (Q.getD z.b []) z.mu z.nu t : ℝ) * D t.1 t.2
          ≤ ∑ t : Col × Col, (resid [] 0 (-z.d) (Q.getD z.a []) (Q.getD z.b []) z.mu z.nu t : ℝ)
            * D t.1 t.2 := by
        refine Finset.single_le_sum (f := fun t : Col × Col =>
          (resid [] 0 (-z.d) (Q.getD z.a []) (Q.getD z.b []) z.mu z.nu t : ℝ) * D t.1 t.2)
          (fun t' _ => ?_) (Finset.mem_univ t)
        have := List.all_eq_true.mp hres t' (mem_allCells t')
        cases hm : inMask m t'
        · simp [hD.zero hm]
        · simp only [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
          exact mul_nonneg (by exact_mod_cast this) (hD.nonneg _ _)
      have h1 : (0 : ℝ) < (resid [] 0 (-z.d) (Q.getD z.a []) (Q.getD z.b []) z.mu z.nu t : ℝ) := by
        exact_mod_cast ht
      have h2 := hD.pos htm
      have := mul_pos h1 h2
      linarith
  simp only [Int.cast_neg] at hid
  nlinarith

/-! ### Orders of the quantities -/

theorem mem_permsF : ∀ (n : Nat) (l L : List Nat), l.length = n → L.Perm l → L ∈ permsF n l
  | 0, l, L, hl, hp => by
    have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    rw [hp.eq_nil]
    simp [permsF]
  | n + 1, l, L, hl, hp => by
    cases L with
    | nil =>
      have := hp.length_eq
      simp at this
      omega
    | cons x L' =>
      have hx : x ∈ l := hp.subset (List.mem_cons_self ..)
      have hp' : L'.Perm (l.erase x) :=
        (List.perm_cons x).mp (hp.trans (List.perm_cons_erase hx))
      have hl' : (l.erase x).length = n := by rw [List.length_erase_of_mem hx]; omega
      simp only [permsF, List.mem_flatMap, List.mem_map]
      exact ⟨x, hx, L', mem_permsF n _ _ hl' hp', rfl⟩

/-- **The indices of `Q` sorted by value**: an element of `permsF` with larger values first. -/
theorem exists_sorted (f : Nat → ℝ) (n : Nat) :
    ∃ L ∈ permsF n (List.range n), ∀ x y : Nat, x < n → y < n → L.idxOf x ≤ L.idxOf y → f y ≤ f x := by
  classical
  let le : Nat → Nat → Bool := fun a b => decide (f b ≤ f a)
  let L := (List.range n).mergeSort le
  have hp : L.Perm (List.range n) := List.mergeSort_perm _ _
  have hs : L.Pairwise (fun a b => le a b = true) := by
    refine List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _
    · simp only [le, decide_eq_true_eq] at hab hbc ⊢
      linarith
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  refine ⟨L, mem_permsF n _ _ (List.length_range) hp, ?_⟩
  intro x y hxn hyn hxy
  have hx : x ∈ L := hp.mem_iff.mpr (List.mem_range.mpr hxn)
  have hy : y ∈ L := hp.mem_iff.mpr (List.mem_range.mpr hyn)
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

/-! ### The action on the quantities -/

theorem qv_img {ρ : List Col} {e : Bool} {q q' : Quant} (h : qimgOk ρ e q q' = true) (D : Table) :
    qv q (fun a b => D (actC ρ e (a, b)).1 (actC ρ e (a, b)).2) = qv q' D := by
  simp only [qimgOk, List.all_eq_true, beq_iff_eq] at h
  have h1 := sum_map_coef q id (fun a b => D (actC ρ e (a, b)).1 (actC ρ e (a, b)).2)
  have h2 := sum_map_coef q (actC ρ e) D
  simp only [id] at h1
  simp only [qv]
  rw [← h1]
  have h3 : (q.map fun x => (x.2 : ℝ) * D (actC ρ e (x.1.1, x.1.2)).1 (actC ρ e (x.1.1, x.1.2)).2).sum
      = (q.map fun x => (x.2 : ℝ) * D (actC ρ e x.1).1 (actC ρ e x.1).2).sum := rfl
  rw [h3, h2]
  exact Finset.sum_congr rfl fun t _ => by rw [h t (mem_allCells t)]

theorem qmap_spec {Q : List Quant} {ρ : List Col} {e : Bool} {a : Nat} (ha : a < Q.length)
    (hlt : (qmap Q ρ e).getD a 0 < Q.length) :
    qimgOk ρ e (Q.getD a []) (Q.getD ((qmap Q ρ e).getD a 0) []) = true := by
  have hlen : a < (qmap Q ρ e).length := by simp [qmap, ha]
  have hget : (qmap Q ρ e).getD a 0
      = ((List.range Q.length).find? fun j => qimgOk ρ e (Q.getD a []) (Q.getD j [])).getD Q.length := by
    simp only [qmap, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ha,
      Option.map_some, Option.getD_some]
  rw [hget] at hlt ⊢
  cases hf : (List.range Q.length).find? (fun j => qimgOk ρ e (Q.getD a []) (Q.getD j [])) with
  | none => rw [hf] at hlt; simp at hlt
  | some j =>
    simp only [Option.getD_some]
    have := List.find?_some hf
    simpa using this

/-! ### The cover lemma -/

theorem getD_mem_of_lt {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem good_table {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6} (hadm : Admissible μ J u v) {m : Nat}
    (hS : tsupp (table μ u v) = maskSet m) : Good m (table μ u v) := by
  obtain ⟨_, hbal, _, _, hrec⟩ := hadm
  have hu := hbal u hrec.1
  have hv := hbal v hrec.2.1
  exact ⟨fun a b => table_nonneg a b, hS, fun a => sum_table_row_balanced hu hv a,
    fun b => sum_table_col_balanced hu hv b⟩

/-- **The cover lemma with quantities.**  If `qcoverOk m Q St regs` and every region of `regs` is
excluded, then `𝒟(S)` is excluded. -/
theorem Excluded.of_qcoverOk {m : Nat} {Q : List Quant} {St : List SCert}
    {regs : List (List TableHyp × List HCert)} (hc : qcoverOk m Q St regs = true)
    (h : ∀ r ∈ regs, Excluded (hReg (maskSet m) r.1)) : Excluded (suppTables (maskSet m)) := by
  intro Ω _ μ _ J u v hadm hR
  have hS : tsupp (table μ u v) = maskSet m := hR
  have hD := good_table hadm hS
  simp only [qcoverOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hSt, hregs⟩, hL⟩ := hc
  obtain ⟨L, hLmem, hord⟩ := exists_sorted (fun i => qv (Q.getD i []) (table μ u v)) Q.length
  -- the strict relations hold in the sorted order
  have hstrict : (St.all fun z => decide (L.idxOf z.a < L.idxOf z.b)) = true := by
    refine List.all_eq_true.mpr fun z hz => ?_
    have hzok := hSt z hz
    have hlt := scert_lt hD hzok
    have ha : z.a < Q.length := by
      simp only [scertOk, Bool.and_eq_true, decide_eq_true_eq] at hzok; exact hzok.1.1.1.2
    have hb : z.b < Q.length := by
      simp only [scertOk, Bool.and_eq_true, decide_eq_true_eq] at hzok; exact hzok.1.1.2
    by_contra hcon
    simp only [decide_eq_true_eq, not_lt] at hcon
    have := hord z.b z.a hb ha hcon
    linarith
  rcases hL L hLmem with hno | ⟨gm, hgm, r, hr, hall⟩
  · rw [hstrict] at hno; cases hno
  obtain ⟨⟨g, mp⟩, rfl⟩ : ∃ p : (List Col × Bool) × List Nat, p = gm := ⟨gm, rfl⟩
  simp only [List.mem_filter, List.mem_map, List.all_eq_true, decide_eq_true_eq] at hgm
  obtain ⟨⟨g', hg', hgeq⟩, hmplt⟩ := hgm
  simp only [Prod.mk.injEq] at hgeq
  obtain ⟨rfl, rfl⟩ := hgeq
  -- the transported table
  obtain ⟨hinj, hfix⟩ := stab_spec hg'
  let σ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective (fun x : Col => g'.1.getD x.val 0) (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ x, σ x = g'.1.getD x.val 0 := fun x => rfl
  have heq : table μ (actPair (σ.symm, g'.2) u v).1 (actPair (σ.symm, g'.2) u v).2
      = fun a b => table μ u v (actC g'.1 g'.2 (a, b)).1 (actC g'.1 g'.2 (a, b)).2 := by
    funext a b
    exact table_actPair_symm σ g'.1 hσ g'.2 u v a b
  have hadm' := hadm.act (σ.symm, g'.2)
  have hS' : tsupp (table μ (actPair (σ.symm, g'.2) u v).1 (actPair (σ.symm, g'.2) u v).2)
      = maskSet m := by
    rw [heq]
    ext s
    rw [mem_tsupp, mem_maskSet]
    have h1 : 0 < table μ u v (actC g'.1 g'.2 (s.1, s.2)).1 (actC g'.1 g'.2 (s.1, s.2)).2
        ↔ actC g'.1 g'.2 (s.1, s.2) ∈ maskSet m := by
      rw [← hS, mem_tsupp]
    rw [h1, mem_maskSet]
    simp only [fixesOk, List.all_eq_true, beq_iff_eq] at hfix
    have := hfix (s.1, s.2) (mem_allCells _)
    simp only [idx]
    rw [this]
  have hD' := good_table hadm' hS'
  refine h r hr Ω μ _ _ _ hadm' ⟨hS', fun hh hhm => ?_⟩
  -- every hypothesis of the region holds for the transported table
  obtain ⟨hlen, hzip⟩ := hregs r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hhm
  have hi2 : i < r.2.length := by rw [← hlen]; exact hi
  have hpair : (r.1[i], r.2[i]) ∈ r.1.zip r.2 := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hi2], by simp⟩
  have hz := hzip _ hpair
  refine hcert_holds hD' hz ?_
  by_cases hc0 : r.2[i].c = 0
  · exact Or.inl hc0
  right
  have hab : r.2[i].a < Q.length ∧ r.2[i].b < Q.length := by
    simp only [hcertOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hz
    exact hz.1.1.2.resolve_left hc0
  have hle := (hall r.2[i] (List.getElem_mem hi2)).resolve_left hc0
  have hlenmp : (qmap Q g'.1 g'.2).length = Q.length := by simp [qmap]
  have hma : (qmap Q g'.1 g'.2).getD r.2[i].a 0 < Q.length :=
    hmplt _ (getD_mem_of_lt (by rw [hlenmp]; exact hab.1))
  have hmb : (qmap Q g'.1 g'.2).getD r.2[i].b 0 < Q.length :=
    hmplt _ (getD_mem_of_lt (by rw [hlenmp]; exact hab.2))
  rw [heq, qv_img (qmap_spec hab.1 hma), qv_img (qmap_spec hab.2 hmb)]
  exact hord _ _ hma hmb hle

end Erdos811.Cover
