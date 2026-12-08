/-
What each clause family of the class (a) formulas says under the intended assignment `asg T`
(`Erdos811/Census/Sound.lean`) (lane L-LEAN-QA):

* the scope (`permCl`, `totCl`, `nscCl`, DIAGA) has a true literal for `T` of class (a), NONF for `T` not
  forcing, LEX for `T` of least key (class (b)'s `lexCl_sat`, unchanged);
* a false blocking clause `blockCl h I` means `gimg (ginv (gamIt h)) T = maskSet I`;
* a false cube clause `cubeImgCl h pos neg` means that `gimg (ginv (gamIt h)) T` matches `(pos, neg)`;
* `underUnits`: a false clause of `underUnits units body` lies in `body` when all units are true;
* the leaves of every `STree` cover every assignment;
* class (a) and "not forcing" are invariant under Γ.
-/
import Erdos811.QA.Bridge
import Erdos811.Census.Sound
import Erdos811.Census.ClassBInv

namespace Erdos811.QA

open Erdos811.Census (Cell Gam act ginv gimg gmul idx cellOf asg Falsified maskSet ClassA TotalSupport scMask
  Matches CubeRec mem_gimg ginv_ginv act_ginv_act asg_idx idx_lt cellOf_idx mem_maskSet litTrue_pl litTrue_nl)

theorem qpl (v : Nat) : QA.pl v = Census.pl v := rfl
theorem qnl (v : Nat) : QA.nl v = Census.nl v := rfl

/-! ### Units -/

theorem mem_body_of_underUnits {a : Nat → Bool} {units : List Int} {body : List (List Int)} {c : List Int}
    (hu : ∀ l ∈ units, litTrue a l = true) (hc : c ∈ underUnits units body) (hf : Falsified a c) :
    c ∈ body := by
  simp only [underUnits, List.mem_append, List.mem_filter, List.mem_map] at hc
  rcases hc with ⟨h, -⟩ | ⟨l, hl, rfl⟩
  · exact h
  · have := hf l (List.mem_singleton_self _); rw [hu l hl] at this; cases this

/-! ### The tree -/

theorem cubesOf_cover (t : STree) (a : Nat → Bool) : ∃ c ∈ cubesOf t, ∀ l ∈ c, litTrue a l = true := by
  induction t with
  | leaf => exact ⟨[], by simp [cubesOf], by simp⟩
  | node v lo hi ihl ihh =>
    cases hv : a v
    · obtain ⟨c, hc, hl⟩ := ihl
      refine ⟨nl v :: c, by simp [cubesOf, hc], ?_⟩
      intro l hl'
      rcases List.mem_cons.1 hl' with rfl | h
      · rw [qnl, litTrue_nl, hv]; rfl
      · exact hl l h
    · obtain ⟨c, hc, hl⟩ := ihh
      refine ⟨pl v :: c, by simp [cubesOf, hc], ?_⟩
      intro l hl'
      rcases List.mem_cons.1 hl' with rfl | h
      · rw [qpl, litTrue_pl, hv]
      · exact hl l h

theorem pieceCube_cover (a : Nat → Bool) (hlen : (cubesOf tree).length = 333) :
    ∃ k < 333, ∀ l ∈ pieceCube k, litTrue a l = true := by
  obtain ⟨c, hc, hl⟩ := cubesOf_cover tree a
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  refine ⟨k, hlen ▸ hk, ?_⟩
  have : pieceCube k = (cubesOf tree)[k] := by
    simp [pieceCube, pieceCubes, hk]
  rw [this]; exact hl

/-! ### Scope clauses for class (a) (the proofs of `totCl_sat`, `nscCl_sat` with `ClassA`) -/

theorem totCl_satA {T : Finset Cell} (hT : ClassA T) {c : List Int} (hc : c ∈ Census.totCl)
    (hf : Falsified (asg T) c) : False := by
  simp only [Census.totCl, List.mem_map] at hc
  obtain ⟨s, -, rfl⟩ := hc
  have h1 := hf.nl (List.mem_cons_self ..)
  rw [asg_idx] at h1
  obtain ⟨σ, hσ1, hσ2⟩ := hT.2.1 s (by simpa using h1)
  obtain ⟨j, hj, rfl⟩ := Census.permAt_of_mem σ
  have h2 := hf.pl (v := Census.pVar j)
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, by simp [hj, hσ1], rfl⟩))
  rw [Census.asg_pVar T hj] at h2
  simp only [Census.permIn, decide_eq_false_iff_not] at h2
  exact h2 hσ2

theorem nscCl_satA {T : Finset Cell} (hT : ClassA T) {c : List Int} (hc : c ∈ Census.nscCl)
    (hf : Falsified (asg T) c) : False := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨s, hs, hsk⟩ := Finset.not_subset.1 (hT.2.2 k)
  have hin : inMask k s.1 s.2 = false := by simpa [scMask] using hsk
  have := hf.pl (v := idx s) (List.mem_map.2 ⟨s, by simp [Census.mem_allCells, hin], rfl⟩)
  rw [asg_idx] at this
  simp [hs] at this

theorem idx_diag (a : Fin 6) : 7 * a.val = idx (a, a) := by simp only [idx]; omega

theorem diagA_sat {T : Finset Cell} (hT : ClassA T) (hf : Falsified (asg T) diagACl) : False := by
  obtain ⟨a, ha⟩ := hT.1
  have := hf.nl (v := 7 * a.val) (by simp only [diagACl, qnl, List.mem_map, List.mem_range]; exact ⟨a.val, a.isLt, rfl⟩)
  rw [idx_diag, asg_idx] at this
  simp [ha] at this

theorem idx_fin6 {r v : Nat} (hr : r < 6) (hv : v < 6) : 6 * r + v = idx (fin6 r, fin6 v) := by
  simp only [idx, fin6]; omega

theorem nonf_sat {T : Finset Cell} (hT : ¬ Forcing T) {c : List Int} (hc : c ∈ nonfCl)
    (hf : Falsified (asg T) c) : False := by
  simp only [nonfCl, List.mem_map, List.mem_filter, List.mem_range] at hc
  obtain ⟨j, ⟨hj, hfj⟩, rfl⟩ := hc
  apply hT
  refine ⟨Census.permAt j, forcingType_of_isForcingT hj hfj, ?_⟩
  intro s hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  have hv := hf.nl (v := 6 * i.val + ap (permAtN j) i.val)
    (by simp only [qnl, List.mem_map, List.mem_range]; exact ⟨i.val, i.isLt, rfl⟩)
  rw [permAtN_eq hj i.isLt] at hv
  have e : 6 * i.val + (Census.permAt j (fin6 i.val)).val = idx (i, Census.permAt j i) := by
    have : fin6 i.val = i := by ext; simp [fin6, Nat.mod_eq_of_lt i.isLt]
    simp only [this, idx]
  rw [e, asg_idx] at hv
  simpa using hv

/-- The scope part of a piece has a true literal under `asg T`. -/
theorem baseN_sat {T : Finset Cell} (hA : ClassA T) (hN : ¬ Forcing T)
    (hmin : ∀ g : Gam, Census.key T ≤ Census.key (gimg g T)) {c : List Int} (hc : c ∈ baseN)
    (hf : Falsified (asg T) c) : False := by
  obtain ⟨e1, e2, e3, e4⟩ := gen_eq
  simp only [baseN, List.mem_append, List.mem_singleton, e1, e2, e3, e4] at hc
  rcases hc with ((((hc | hc) | hc) | rfl) | hc) | hc
  · exact Census.permCl_sat hc hf
  · exact totCl_satA hA hc hf
  · exact nscCl_satA hA hc hf
  · exact diagA_sat hA hf
  · exact nonf_sat hN hc hf
  · exact Census.lexCl_sat hmin hc hf

/-- The scope part of the forcing formulas has a true literal under `asg T`. -/
theorem fbScope_sat {T : Finset Cell} (hA : ClassA T) {c : List Int} (hc : c ∈ fbScopeN)
    (hf : Falsified (asg T) c) : False := by
  obtain ⟨e1, e2, e3, -⟩ := gen_eq
  simp only [fbScopeN, List.mem_append, List.mem_singleton, e1, e2, e3] at hc
  rcases hc with ((hc | hc) | hc) | rfl
  · exact Census.permCl_sat hc hf
  · exact totCl_satA hA hc hf
  · exact nscCl_satA hA hc hf
  · exact diagA_sat hA hf

/-! ### Blocking and cube clauses -/

theorem cm_idx {k : Nat} (hk : k < 1440) (s : Cell) : cm k (idx s) = idx (act (gamIt k) s) := by
  rw [cm_eq hk (idx_lt s), cellOf_idx]

theorem blockCl_eq {T : Finset Cell} {h I : Nat} (hh : h < 1440) (hf : Falsified (asg T) (blockCl h I)) :
    gimg (ginv (gamIt h)) T = maskSet I := by
  ext s
  rw [mem_gimg, ginv_ginv, mem_maskSet]
  have hm : (if I.testBit (idx s) then nl (cm h (idx s)) else pl (cm h (idx s))) ∈ blockCl h I :=
    List.mem_map.2 ⟨idx s, List.mem_range.2 (idx_lt s), rfl⟩
  rw [cm_idx hh] at hm
  by_cases hb : I.testBit (idx s) = true
  · simp only [hb, ↓reduceIte, qnl] at hm
    have := hf.nl hm; rw [asg_idx] at this; simpa [hb] using this
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, qpl] at hm
    have := hf.pl hm; rw [asg_idx] at this; simpa [hb] using this

theorem cubeImg_matches {T : Finset Cell} {h pos neg : Nat} (hh : h < 1440)
    (hf : Falsified (asg T) (cubeImgCl h pos neg)) (gid : Nat) :
    Matches (gimg (ginv (gamIt h)) T) ⟨gid, pos, neg⟩ := by
  constructor
  · intro s hs
    rw [mem_maskSet] at hs
    have := hf.nl (v := cm h (idx s))
      (List.mem_append_left _ (List.mem_map.2 ⟨idx s, List.mem_filter.2 ⟨List.mem_range.2 (idx_lt s), hs⟩, rfl⟩))
    rw [cm_idx hh, asg_idx] at this
    rw [mem_gimg, ginv_ginv]; simpa using this
  · rw [Finset.disjoint_left]
    intro s hs hsT
    rw [mem_maskSet] at hs
    have := hf.pl (v := cm h (idx s))
      (List.mem_append_right _ (List.mem_map.2 ⟨idx s, List.mem_filter.2 ⟨List.mem_range.2 (idx_lt s), hs⟩, rfl⟩))
    rw [cm_idx hh, asg_idx] at this
    rw [mem_gimg, ginv_ginv] at hsT
    simp [hsT] at this

/-! ### Γ-invariance -/

theorem classA_gimg {S : Finset Cell} (hS : ClassA S) (g : Gam) : ClassA (gimg g S) := by
  obtain ⟨⟨a, ha⟩, ht, hn⟩ := hS
  obtain ⟨π, b⟩ := g
  refine ⟨⟨π a, ?_⟩, ?_, ?_⟩
  · rw [mem_gimg]
    cases b <;> simpa [act, ginv] using ha
  · intro s hs
    rw [mem_gimg] at hs
    obtain ⟨σ, h1, h2⟩ := ht _ hs
    cases b
    · simp only [act, ginv, Bool.false_eq_true, ↓reduceIte] at h1
      refine ⟨π * σ * π⁻¹, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        rw [h1]; simp
      · intro i
        rw [mem_gimg]
        simpa [act, ginv, Equiv.Perm.mul_apply] using h2 (π⁻¹ i)
    · simp only [act, ginv, ↓reduceIte] at h1
      refine ⟨π * σ⁻¹ * π⁻¹, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        rw [← h1]; simp
      · intro i
        rw [mem_gimg]
        have := h2 (σ⁻¹ (π⁻¹ i))
        simpa [act, ginv, Equiv.Perm.mul_apply] using this
  · intro k hsub
    obtain ⟨k', hk'⟩ := Census.maskImage_check (π, b) k
    apply hn k'
    intro s hs
    have hs' : act (π, b) s ∈ gimg (π, b) S := by rw [mem_gimg, act_ginv_act]; exact hs
    have h2 := hsub hs'
    simp only [scMask, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
    rw [hk']; exact h2

theorem mem_permCells {σ : Equiv.Perm (Fin 6)} {s : Cell} : s ∈ permCells σ ↔ σ s.1 = s.2 := by
  simp only [permCells, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h; exact ⟨s.1, by rw [h]⟩

theorem forcing_gimg {S : Finset Cell} (hS : Forcing S) (g : Gam) : Forcing (gimg g S) := by
  obtain ⟨σ, hty, hsub⟩ := hS
  obtain ⟨π, b⟩ := g
  cases b
  · refine ⟨π * σ * π⁻¹, by rw [Equiv.Perm.cycleType_conj]; exact hty, ?_⟩
    intro s hs
    rw [mem_permCells] at hs
    rw [mem_gimg]
    apply hsub
    rw [mem_permCells]
    simp only [act, ginv, Bool.false_eq_true, ↓reduceIte]
    rw [← hs]; simp
  · refine ⟨π * σ⁻¹ * π⁻¹, by rw [Equiv.Perm.cycleType_conj, Equiv.Perm.cycleType_inv]; exact hty, ?_⟩
    intro s hs
    rw [mem_permCells] at hs
    rw [mem_gimg]
    apply hsub
    rw [mem_permCells]
    simp only [act, ginv, ↓reduceIte]
    rw [← hs]; simp

theorem gimg_ginv_gimg (γ : Gam) (S : Finset Cell) : gimg (ginv γ) (gimg γ S) = S := by
  ext s; rw [mem_gimg, mem_gimg, ginv_ginv, act_ginv_act]

theorem not_forcing_gimg {S : Finset Cell} (hS : ¬ Forcing S) (g : Gam) : ¬ Forcing (gimg g S) := by
  intro h; apply hS; have := forcing_gimg h (ginv g); rwa [gimg_ginv_gimg] at this

end Erdos811.QA
