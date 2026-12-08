/-
The class (a) case analysis from the unsatisfiability of the 335 formulas (lane L-LEAN-QA).  The certificates
enter as hypotheses here (`hfb`, `hpc`); `Erdos811/QA/Complete.lean` discharges them with `Certs`.

Forcing part (L-QA lemmas A1–A5): a forcing `σ ⊆ S` is conjugate to a base permutation `β` (same cycle type,
`Equiv.Perm.isConj_iff_cycleType_eq`), so `T = (π, id) • S` is of class (a) and contains `β`; the formula
`fbCl b` has a false clause under `asg T`; the units (`β ⊆ T`) and the scope are true, so it is a cube image or
a listed image.

Non-forcing part (B1–B4, C): `T` the member of least key of the orbit (class (b)'s `exists_lexLeader`,
`lexLeader_min`); `T` lies in the cube of some leaf `k` of the split tree; `pieceCl recData k` has a false
clause; the units, the scope, NONF and LEX are true, so it is the blocking clause of a record `r` of piece `k`:
`(itG r.h)⁻¹ • T = I_r`.
-/
import Erdos811.QA.Sound
import Erdos811.QA.Counts

namespace Erdos811.QA

open Erdos811.Census (Cell Gam act ginv gimg gmul idx cellOf asg Falsified maskSet ClassA Matches mem_gimg
  ginv_ginv asg_idx gimg_gmul litTrue_pl)

/-! ### Forcing part -/

theorem baseLits_true {b : Nat} (hb : b < 2) {T : Finset Cell} (hbase : permCells (baseP b) ⊆ T) :
    ∀ l ∈ baseLits b, litTrue (asg T) l = true := by
  intro l hl
  simp only [baseLits, List.mem_map, List.mem_range] at hl
  obtain ⟨r, hr, rfl⟩ := hl
  rw [qpl, litTrue_pl, baseT_eq hb hr]
  have e : 6 * r + (baseP b (fin6 r)).val = idx (fin6 r, baseP b (fin6 r)) := by
    simp only [idx, fin6, Nat.mod_eq_of_lt hr]
  rw [e, asg_idx]
  simpa using hbase (mem_permCells.2 rfl)

theorem fb_clause {b : Nat} (hb : b < 2) (hfb : DimacsUnsat (fbCl b)) {T : Finset Cell} (hA : ClassA T)
    (hbase : permCells (baseP b) ⊆ T) :
    ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g T) c.cube) ∨ gimg g T ∈ listedA := by
  obtain ⟨c, hc, hf⟩ := hfb (asg T)
  have hf : Falsified (asg T) c := hf
  have hc' := mem_body_of_underUnits (baseLits_true hb hbase) hc hf
  simp only [fbBody, List.mem_append] at hc'
  rcases hc' with (hc | hc) | hc
  · exact (fbScope_sat hA hc hf).elim
  · simp only [cubeCls, List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨cu, hcu, h, hh, rfl⟩ := hc
    exact ⟨ginv (gamIt h), Or.inl ⟨⟨cu.idx, cu.off, cu.level, ⟨cu.idx, cu.pos, cu.neg⟩⟩,
      List.mem_map.2 ⟨cu, hcu, rfl⟩, cubeImg_matches hh hf cu.idx⟩⟩
  · simp only [listedCls, List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨R, hR, h, hh, rfl⟩ := hc
    exact ⟨ginv (gamIt h), Or.inr (List.mem_map.2 ⟨R, hR, (blockCl_eq hh hf).symm⟩)⟩

/-- A permutation inside `S`, conjugated by `π`, lies inside `(π, id) • S`. -/
theorem permCells_conj_sub {σ : Equiv.Perm (Fin 6)} {S : Finset Cell} (h : permCells σ ⊆ S)
    (π : Equiv.Perm (Fin 6)) : permCells (π * σ * π⁻¹) ⊆ gimg (π, false) S := by
  intro s hs
  rw [mem_permCells] at hs
  rw [mem_gimg]
  apply h
  rw [mem_permCells]
  simp only [act, ginv, Bool.false_eq_true, ↓reduceIte]
  rw [← hs]; simp

/-- A forcing permutation is conjugate to one of the two base permutations (A2). -/
theorem conj_base {σ : Equiv.Perm (Fin 6)} (h : σ.cycleType = {3, 3} ∨ σ.cycleType = {6}) :
    ∃ b < 2, ∃ π : Equiv.Perm (Fin 6), π * σ * π⁻¹ = baseP b := by
  rcases h with h | h
  · obtain ⟨π, hπ⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 (h.trans base33_type.symm))
    exact ⟨0, by omega, π, by simpa [baseP] using hπ⟩
  · obtain ⟨π, hπ⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 (h.trans base6_type.symm))
    exact ⟨1, by omega, π, by simpa [baseP] using hπ⟩

theorem forcing_complete_of (hfb : ∀ b < 2, DimacsUnsat (fbCl b)) (S : Finset Cell) (hS : ClassA S)
    (hF : Forcing S) :
    ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA := by
  obtain ⟨σ, hty, hsub⟩ := hF
  obtain ⟨b, hb, π, hπ⟩ := conj_base hty
  have hbase : permCells (baseP b) ⊆ gimg (π, false) S := hπ ▸ permCells_conj_sub hsub π
  obtain ⟨g, hg⟩ := fb_clause hb (hfb b hb) (classA_gimg hS (π, false)) hbase
  exact ⟨gmul g (π, false), by rw [gimg_gmul]; exact hg⟩

/-! ### Non-forcing part -/

theorem nonforcing_complete_of (hpc : ∀ k < 333, DimacsUnsat (pieceCl recData k)) (S : Finset Cell)
    (hS : ClassA S) (hF : ¬ Forcing S) :
    ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨ gimg g S ∈ namedQR := by
  obtain ⟨g0, hg0⟩ := Census.exists_lexLeader S
  have hA := classA_gimg hS g0
  have hN := not_forcing_gimg hF g0
  have hmin := Census.lexLeader_min hg0
  obtain ⟨k, hk, hcube⟩ := pieceCube_cover (asg (gimg g0 S)) tree_len
  obtain ⟨c, hc, hf⟩ := hpc k hk (asg (gimg g0 S))
  have hf : Falsified (asg (gimg g0 S)) c := hf
  have hc' := mem_body_of_underUnits hcube hc hf
  simp only [pieceBody, List.mem_append, List.mem_map] at hc'
  rcases hc' with hc | ⟨r, hr, rfl⟩
  · exact (baseN_sat hA hN hmin hc hf).elim
  · have hrA : r ∈ allRecs recData := List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hr⟩
    obtain ⟨hh, ht⟩ := recs_ok hrA
    have heq := blockCl_eq hh hf
    rw [← gimg_gmul] at heq
    refine ⟨gmul (ginv (gamIt r.h)) g0, ?_⟩
    rw [heq]
    by_cases h5 : r.tag < 5
    · exact Or.inl ⟨(tabOf r.tag, maskSet r.img),
        List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hrA, by simpa using h5⟩, rfl⟩, rfl⟩
    · by_cases h6 : r.tag = 5
      · exact Or.inr (Or.inl (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hrA, by simp [h6]⟩, rfl⟩))
      · have h7 : r.tag = 6 := by omega
        exact Or.inr (Or.inr (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hrA, by simp [h7]⟩, rfl⟩))

end Erdos811.QA
