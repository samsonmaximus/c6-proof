/-
The engine, end to end: from "the checker accepts this certificate file and this LRAT proof" to a
statement about families of words.
-/
import Erdos811.Engine.Main
import Erdos811.Engine.Cert
import Erdos811.Engine.Cube

open MeasureTheory

namespace Erdos811.Engine

/-- **From a certificate file to a theorem** (instances without hypotheses and mixed rows).
If `checkCert json lrat S d = true`, i.e. the certificate file `json` is read as an instance with
support `S`, the instance is legal for coverage depth `d`, every cut of the file (and every image
of a cut under a listed map) passes its side conditions in integer arithmetic, and `lrat` is an
LRAT refutation of the clause set that `Engine.clauseSet` defines, then:

no rainbow-free `d`-covering family of balanced words on a probability space has a pair of record
whose table has support `S`. -/
theorem no_record_of_checkCert {json lrat : String} {S : List (Col × Col)} {d : ℕ}
    (h : checkCert json lrat S d = true)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
    (hcov : Covering μ d J) (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) : False := by
  unfold checkCert at h
  split at h
  · rename_i L _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hSeq, hPeq⟩, hh⟩, hm⟩, hc⟩ := h
    refine no_record_of_check hc (fun wd _ _ i r hr => ?_) hm hbal hrf hcov hrec
      (by rw [hSeq]; exact fun a b => (hS a b).mp) (by rw [hPeq]; exact fun a b => (hS a b).mpr)
    have : L.I.hyps.size = 0 := by simpa using hh
    have hi : i < L.I.hyps.size := by
      by_contra hcon
      rw [Array.getElem?_eq_none (by omega)] at hr
      cases hr
    omega
  · cases h

/-- A hypothesis on the table holds: `∑ c · D_uv(a, b) ≥ κ / 6`. -/
def TableHyp.Holds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u v : Ω → Fin 6)
    (h : TableHyp) : Prop :=
  (h.2 : ℝ) / 6 ≤ (h.1.map fun e => (e.2 : ℝ) * table μ u v e.1.1 e.1.2).sum

/-- The hypotheses of an instance hold in every configuration if the table satisfies them. -/
theorem hyps_hold {k : ℕ} {I : Inst k} {d : ℕ} {H : List TableHyp}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v : Ω → Fin 6}
    (hleg : I.legal d = true) (hh : I.hyps.toList = H.map TableHyp.toRow)
    (hH : ∀ t ∈ H, t.Holds μ u v) (wd : Wd k → Ω → Fin 6) (h0 : wd 0 = u) (h1 : wd 1 = v)
    (i : ℕ) (r : Row) (hr : I.hyps[i]? = some r) : RowHolds μ I wd r := by
  have hmem : r ∈ I.hyps.toList := by
    rw [Array.mem_toList_iff]
    exact Array.mem_of_getElem? hr
  rw [hh] at hmem
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
  have := hH t ht
  unfold TableHyp.Holds at this
  unfold RowHolds rowVal TableHyp.toRow
  simp only [List.map_map]
  convert this using 3
  funext e
  simp only [Function.comp, table]
  congr 2
  rw [Inst.legal_root hleg]
  ext x
  simp [cls, h0, h1]

/-- **From a certificate file to a theorem** (instances with hypotheses on the table, without
mixed rows).  If `checkCertH json lrat S H d = true`, then no rainbow-free `d`-covering family of
balanced words on a probability space has a pair of record whose table has support `S` and
satisfies the linear hypotheses `H`. -/
theorem no_record_of_checkCertH {json lrat : String} {S : List (Col × Col)} {H : List TableHyp}
    {d : ℕ} (h : checkCertH json lrat S H d = true)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
    (hcov : Covering μ d J) (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v) : False := by
  unfold checkCertH at h
  split at h
  · rename_i L _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hSeq, hPeq⟩, hh⟩, hm⟩, hc⟩ := h
    have hleg : L.I.legal d = true := by
      simp only [check, Bool.and_eq_true] at hc
      exact hc.1.1.1
    exact no_record_of_check hc (fun wd h0 h1 i r hr => hyps_hold hleg hh hH wd h0 h1 i r hr)
      hm hbal hrf hcov hrec (by rw [hSeq]; exact fun a b => (hS a b).mp)
      (by rw [hPeq]; exact fun a b => (hS a b).mpr)
  · cases h

/-- **From a certificate file to a theorem** (one coverage word under the root and one zero row:
the instances (C1) and (C2) of the row dichotomy, paper §5.6).  If
`checkCertZ json lrat S H T c Z r d = true`, then in every rainbow-free family of balanced words
with a pair of record `(u, v)` whose table has support `S` and satisfies `H`: every word `w` of
the family that has colour `c` on a positive part of the class of the cell `T` has colour `r` on a
positive part of the class of the cell `Z`. -/
theorem zero_row_of_checkCertZ {json lrat : String} {S : List (Col × Col)} {H : List TableHyp}
    {T Z : Col × Col} {c r : Col} {d : ℕ} (h : checkCertZ json lrat S H T c Z r d = true)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
    (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ S) (hH : ∀ t ∈ H, t.Holds μ u v)
    (w : Ω → Fin 6) (hw : w ∈ J)
    (hT : 0 < μ.real {x | u x = T.1 ∧ v x = T.2 ∧ w x = c}) :
    0 < μ.real {x | u x = Z.1 ∧ v x = Z.2 ∧ w x = r} := by
  unfold checkCertZ at h
  split at h
  swap
  · cases h
  rename_i L _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hSeq, hPeq⟩, hh⟩, hdefs⟩, hW1⟩, hmr⟩, hc⟩ := h
  have hleg : L.I.legal d = true := by
    simp only [check, Bool.and_eq_true] at hc
    exact hc.1.1.1
  have hsz : L.I.defs.size = 1 := by
    have := congrArg List.length hdefs
    simpa using this
  have hk : 0 < L.k := by
    have := Inst.legal_size hleg
    omega
  have hx : (wix L.k 0).val = 2 := wix_val hk
  have hx0 : wix L.k 0 ≠ 0 := fun heq => by
    have := congrArg Fin.val heq
    rw [hx] at this
    simp at this
  have hx1 : wix L.k 0 ≠ 1 := fun heq => by
    have := congrArg Fin.val heq
    rw [hx] at this
    simp at this
  by_contra hzero
  have hzero' : μ.real {x | u x = Z.1 ∧ v x = Z.2 ∧ w x = r} = 0 :=
    le_antisymm (not_lt.mp hzero) measureReal_nonneg
  let wd : Wd L.k → Ω → Fin 6 := fun x => if x = 0 then u else if x = 1 then v else w
  have h0 : wd 0 = u := by simp [wd]
  have h1 : wd 1 = v := by
    have : (1 : Wd L.k) ≠ 0 := by simp
    simp [wd, this]
  have h2 : wd (wix L.k 0) = w := by simp [wd, hx0, hx1]
  refine check_sound_ctx hc (wd := wd)
    { bal := hbal, rf := hrf, record := hrec,
      supp := by rw [hSeq]; exact fun a b => (hS a b).mp,
      pos := by rw [hPeq]; exact fun a b => (hS a b).mpr,
      mem := fun x => ?_, w0 := h0, w1 := h1, cover := fun j wdef hj _ => ?_,
      hyp := hyps_hold hleg hh hH wd h0 h1, mrow := fun i r' hr => ?_ }
  · simp only [wd]
    split_ifs
    · exact hrec.1
    · exact hrec.2.1
    · exact hw
  · -- the only coverage word is `w`
    have hj0 : j = 0 := by
      have : j < L.I.defs.size := by
        by_contra hcon
        rw [Array.getElem?_eq_none (by omega)] at hj
        cases hj
      omega
    have hmem : (wdef.base, wdef.col) ∈ L.I.defs.toList.map (fun w => (w.base, w.col)) :=
      List.mem_map.mpr ⟨wdef, by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hj, rfl⟩
    rw [hdefs] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    have : cls wd (wdef.cov j) = {x | u x = T.1 ∧ v x = T.2 ∧ w x = c} := by
      ext x
      simp [cls, WordDef.cov, hmem.1, hmem.2, hj0, h0, h1, h2]
    rw [Present, this]
    exact hT
  · -- the zero row holds because the mass of the type `(Z, r)` is zero
    have hmem : r' ∈ L.I.mrows.toList := by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hr
    rw [hmr] at hmem
    simp only [List.mem_singleton] at hmem
    have : cls wd ((L.I.W 1).zip [Z.1, Z.2, r]) = {x | u x = Z.1 ∧ v x = Z.2 ∧ w x = r} := by
      ext x
      simp [cls, hW1, h0, h1, h2]
    rw [hmem]
    simp [RowHolds, rowVal, this, hzero']

/-- **From a certificate file of universal instances to a theorem** (paper Theorem 5.10,
cubes).  If `checkCubes json lrat cubes d = true`, then no rainbow-free `d`-covering family of
balanced words on a probability space has a pair of record `(u, v)` whose table has a support
that matches one of the cubes: all cells of `cb.1` present and all cells of `cb.2` absent. -/
theorem no_record_of_checkCubes {json lrat : String} {cubes : List Cube} {d : ℕ}
    (h : checkCubes json lrat cubes d = true)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
    (hcov : Covering μ d J) (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (cb : Cube) (hcb : cb ∈ cubes) (hpos : ∀ s ∈ cb.1, 0 < table μ u v s.1 s.2)
    (hneg : ∀ s ∈ cb.2, table μ u v s.1 s.2 = 0) : False := by
  unfold checkCubes at h
  split at h
  · rename_i U _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hS, hP⟩, hh⟩, hm⟩, -⟩, hc⟩ := h
    exact no_record_of_checkBatch hc hS hP hh hm hbal hrf hcov hrec cb hcb hpos
      (fun s hs hlt => by rw [hneg s hs] at hlt; exact lt_irrefl _ hlt)
  · cases h

end Erdos811.Engine
