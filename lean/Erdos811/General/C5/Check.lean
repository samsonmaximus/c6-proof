/-
Lane L-LEANC5: **Lemma C** (the certificate inequality (*) of `prover/frontier/C5/NOTES.md` §3) in
the form `lemmaC : ∀ H : Fin 10 → Fin 5, Λ₀ ≤ Vdef H`.

All uses of `native_decide` in the C₅ development are in this file, in the lemmas named `nd_*`:
* `nd_perm_inj`, `nd_perm_injective`: `perm` lists 120 distinct permutations of `Fin 5`;
* `nd_yinv`: the balance multipliers are invariant under the 10 transpositions of colours;
* `nd_bounds`: entry bounds `|G_s| ≤ Mσ` (`s = aaa, aab, abc`), `|G_one| ≤ M1`, `|Y| ≤ My`;
* `nd_main`: `Vfast H ≥ Λ₀` for the 86 472 restricted growth strings `H` (enumerated among the
  `5^9` colourings with `H 0 = 0`).

The reduction from all `5^10` colourings to restricted growth strings is proved (colour
invariance of `Vdef` and `exists_rgs`), as is `Vfast = Vdef` (the tables are `Array.ofFn` of the
defining sums).
-/
import Erdos811.General.C5.Defs
import Mathlib.GroupTheory.Perm.Sign

open Finset

namespace Erdos811Gen.C5

/-! ### Computational facts (`native_decide`) -/

theorem nd_perm_inj : ∀ i : Fin 120, Function.Injective (perm i) := by native_decide

theorem nd_perm_injective : Function.Injective perm := by native_decide

/-- Invariance of the balance multipliers under transpositions of colours (all codes `t`). -/
def yInvB : Bool :=
  allBelow (fun t => (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
    Yarr[code7 (Equiv.swap x y (dg t 1)) (Equiv.swap x y (dg t 5)) (Equiv.swap x y (dg t 25))
      (Equiv.swap x y (dg t 125)) (Equiv.swap x y (dg t 625)) (Equiv.swap x y (dg t 3125))
      (Equiv.swap x y (dg t 15625))]! == Yarr[t]!) 78125

theorem nd_yinv : yInvB = true := by native_decide

def Mσ : ℤ := 47478271042092
def M1 : ℤ := 35306791027
def My : ℤ := 420290

theorem nd_bounds :
    ((Garr0.all fun v => decide (|v| ≤ Mσ)) && (Garr1.all fun v => decide (|v| ≤ Mσ)) &&
      (Garr2.all fun v => decide (|v| ≤ Mσ)) && (Garr3.all fun v => decide (|v| ≤ M1)) &&
      (Yarr.all fun v => decide (|v| ≤ My))) = true := by native_decide

/-- **The finite check of Lemma C** on restricted growth strings. -/
theorem nd_main : allBelow checkAt 1953125 = true := by native_decide

/-! ### Consequences of the computations -/

theorem allBelow_spec {p : ℕ → Bool} {n : ℕ} (h : allBelow p n = true) : ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

theorem perm_bij (i : Fin 120) : Function.Bijective (perm i) :=
  Finite.injective_iff_bijective.mp (nd_perm_inj i)

/-- The permutation number `i` as an `Equiv.Perm`. -/
noncomputable def toPerm (i : Fin 120) : Equiv.Perm (Fin 5) := Equiv.ofBijective (perm i) (perm_bij i)

@[simp] theorem toPerm_apply (i : Fin 120) (c : Fin 5) : toPerm i c = perm i c := rfl

theorem toPerm_bijective : Function.Bijective toPerm := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => nd_perm_injective (funext fun c => ?_), ?_⟩
  · have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ c) h
    simpa using this
  · rw [Fintype.card_perm]; rfl

noncomputable def ePerm : Fin 120 ≃ Equiv.Perm (Fin 5) := Equiv.ofBijective toPerm toPerm_bijective

/-- Sums over the 120 permutations are invariant under right composition with a permutation. -/
theorem perm_sum_comp {M : Type*} [AddCommMonoid M] (F : (Fin 5 → Fin 5) → M) (g : Equiv.Perm (Fin 5)) :
    ∑ i : Fin 120, F (perm i ∘ g) = ∑ i : Fin 120, F (perm i) := by
  have h1 : ∀ G : Equiv.Perm (Fin 5) → M, ∑ i : Fin 120, G (ePerm i) = ∑ σ, G σ :=
    fun G => Equiv.sum_comp ePerm G
  have hcoe : ∀ i, (⇑(ePerm i) : Fin 5 → Fin 5) = perm i := fun i => rfl
  have h2 := h1 fun σ => F (⇑σ ∘ ⇑g)
  have h3 := h1 fun σ => F ⇑σ
  simp only [hcoe] at h2 h3
  rw [h2, h3]
  have : ∀ σ : Equiv.Perm (Fin 5), F (⇑σ ∘ ⇑g) = (fun τ : Equiv.Perm (Fin 5) => F ⇑τ) (σ * g) :=
    fun σ => rfl
  simp only [this]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun τ => F ⇑τ)

/-! ### The tables agree with the definitions -/

theorem Gfast_fun : Gfast = GL := funext fun s => funext fun i => funext fun j => Gfast_eq s i j

theorem dg_eq (t m : ℕ) (c : Fin 5) (h : t / m % 5 = c.val) : dg t m = c := Fin.ext h

theorem goodArr_eq (a b c : Fin 5) :
    goodArr[(fl a b c).val]! = univ.filter fun i => isTy (perm i a) (perm i b) (perm i c) := by
  rw [goodArr, ofFn_getElem! _ _ (fl a b c).isLt]
  have e1 : dg (fl a b c).val 25 = a := dg_eq _ _ _ (by simp only [fl]; omega)
  have e2 : dg (fl a b c).val 5 = b := dg_eq _ _ _ (by simp only [fl]; omega)
  have e3 : dg (fl a b c).val 1 = c := dg_eq _ _ _ (by simp only [fl]; omega)
  simp only [e1, e2, e3]

theorem sigTerm_ne_zero {G : Fin 4 → Fin 125 → Fin 125 → ℤ} {h : Fin 5 → Fin 5}
    {a b c x1 x2 x3 y1 y2 y3 : Fin 5} (hne : sigTerm G h a b c x1 x2 x3 y1 y2 y3 ≠ 0) :
    isTy (h a) (h b) (h c) := by
  unfold sigTerm sig at hne
  unfold isTy
  split_ifs at hne with h1 h2 h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exact absurd rfl hne

theorem Kcomp_eq (G : Fin 4 → Fin 125 → Fin 125 → ℤ) (a b c x1 x2 x3 y1 y2 y3 : Fin 5) :
    Kcomp G a b c x1 x2 x3 y1 y2 y3 = Kdef G a b c x1 x2 x3 y1 y2 y3 := by
  unfold Kcomp Kdef
  rw [goodArr_eq, Finset.sum_filter_of_ne]
  intro i _ hne
  exact sigTerm_ne_zero hne

theorem Kfast_eq (a b c x1 x2 x3 y1 y2 y3 : Fin 5) :
    Kfast a b c x1 x2 x3 y1 y2 y3 = Kdef GL a b c x1 x2 x3 y1 y2 y3 := by
  have hk : code9 a b c x1 x2 x3 y1 y2 y3 < 1953125 := by simp only [code9]; omega
  rw [Kfast, Ktab, ofFn_getElem! _ _ hk]
  simp only
  rw [dg_eq _ _ a (by simp only [code9]; omega), dg_eq _ _ b (by simp only [code9]; omega),
    dg_eq _ _ c (by simp only [code9]; omega), dg_eq _ _ x1 (by simp only [code9]; omega),
    dg_eq _ _ x2 (by simp only [code9]; omega), dg_eq _ _ x3 (by simp only [code9]; omega),
    dg_eq _ _ y1 (by simp only [code9]; omega), dg_eq _ _ y2 (by simp only [code9]; omega),
    dg_eq _ _ y3 (by simp only [code9]; omega), Kcomp_eq, Gfast_fun]

theorem K1fast_eq (a b c x y z : Fin 5) : K1fast a b c x y z = K1def GL a b c x y z := by
  have hk : code6 a b c x y z < 15625 := by simp only [code6]; omega
  rw [K1fast, K1tab, ofFn_getElem! _ _ hk]
  simp only
  rw [dg_eq _ _ a (by simp only [code6]; omega), dg_eq _ _ b (by simp only [code6]; omega),
    dg_eq _ _ c (by simp only [code6]; omega), dg_eq _ _ x (by simp only [code6]; omega),
    dg_eq _ _ y (by simp only [code6]; omega), dg_eq _ _ z (by simp only [code6]; omega), Gfast_fun]

theorem Bfast_eq (c t0 t1 t2 t3 t4 t5 : Fin 5) : Bfast c t0 t1 t2 t3 t4 t5 = Bdef c t0 t1 t2 t3 t4 t5 := by
  have hk : code7 c t0 t1 t2 t3 t4 t5 < 78125 := by simp only [code7]; omega
  rw [Bfast, Btab, ofFn_getElem! _ _ hk]
  simp only
  rw [dg_eq _ _ c (by simp only [code7]; omega), dg_eq _ _ t0 (by simp only [code7]; omega),
    dg_eq _ _ t1 (by simp only [code7]; omega), dg_eq _ _ t2 (by simp only [code7]; omega),
    dg_eq _ _ t3 (by simp only [code7]; omega), dg_eq _ _ t4 (by simp only [code7]; omega),
    dg_eq _ _ t5 (by simp only [code7]; omega)]

theorem rd_ofFn (F : Fin 10 → Fin 5) : rd (Array.ofFn F) = F := by
  funext k
  rw [rd, ofFn_getElem! F k.val k.isLt]

theorem Tfast_eq (H : Fin 10 → Fin 5) : Tfast H = Tdef H := by
  simp only [Tfast, Tdef, Kfast_eq, K1fast_eq, Bfast_eq, bal]

theorem Vfast_eq (H : Fin 10 → Fin 5) : Vfast H = Vdef H := by
  simp only [Vfast, Vdef, rd_ofFn, Tfast_eq]

/-! ### Colour invariance -/

theorem Y7_swap (x y c t0 t1 t2 t3 t4 t5 : Fin 5) :
    Y7 (Equiv.swap x y c) (Equiv.swap x y t0) (Equiv.swap x y t1) (Equiv.swap x y t2)
      (Equiv.swap x y t3) (Equiv.swap x y t4) (Equiv.swap x y t5) = Y7 c t0 t1 t2 t3 t4 t5 := by
  set t := code7 c t0 t1 t2 t3 t4 t5 with ht
  have hk : t < 78125 := by simp only [ht, code7]; omega
  have h := allBelow_spec nd_yinv t hk
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq] at h
  have h' := h x y
  rw [dg_eq t 1 c (by simp only [ht, code7]; omega), dg_eq t 5 t0 (by simp only [ht, code7]; omega),
    dg_eq t 25 t1 (by simp only [ht, code7]; omega), dg_eq t 125 t2 (by simp only [ht, code7]; omega),
    dg_eq t 625 t3 (by simp only [ht, code7]; omega), dg_eq t 3125 t4 (by simp only [ht, code7]; omega),
    dg_eq t 15625 t5 (by simp only [ht, code7]; omega)] at h'
  exact h'

theorem Y7_perm (g : Equiv.Perm (Fin 5)) (c t0 t1 t2 t3 t4 t5 : Fin 5) :
    Y7 (g c) (g t0) (g t1) (g t2) (g t3) (g t4) (g t5) = Y7 c t0 t1 t2 t3 t4 t5 := by
  induction g using Equiv.Perm.swap_induction_on generalizing c t0 t1 t2 t3 t4 t5 with
  | one => rfl
  | swap_mul f x y _ ih =>
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Y7_swap, ih]

theorem Bdef_perm (g : Equiv.Perm (Fin 5)) (c t0 t1 t2 t3 t4 t5 : Fin 5) :
    Bdef (g c) (g t0) (g t1) (g t2) (g t3) (g t4) (g t5) = Bdef c t0 t1 t2 t3 t4 t5 := by
  unfold Bdef
  have hs : ∑ c' : Fin 5, Y7 c' (g t0) (g t1) (g t2) (g t3) (g t4) (g t5) =
      ∑ c' : Fin 5, Y7 c' t0 t1 t2 t3 t4 t5 := by
    rw [← Equiv.sum_comp g (fun c' => Y7 c' (g t0) (g t1) (g t2) (g t3) (g t4) (g t5))]
    simp only [Y7_perm]
  rw [Y7_perm, hs]

theorem Kdef_perm (g : Equiv.Perm (Fin 5)) (a b c x1 x2 x3 y1 y2 y3 : Fin 5) :
    Kdef GL (g a) (g b) (g c) (g x1) (g x2) (g x3) (g y1) (g y2) (g y3) =
      Kdef GL a b c x1 x2 x3 y1 y2 y3 :=
  perm_sum_comp (fun h => sigTerm GL h a b c x1 x2 x3 y1 y2 y3) g

theorem K1def_perm (g : Equiv.Perm (Fin 5)) (a b c x y z : Fin 5) :
    K1def GL (g a) (g b) (g c) (g x) (g y) (g z) = K1def GL a b c x y z :=
  perm_sum_comp (fun h => GL 3 (fl (h a) (h b) (h c)) (fl (h x) (h y) (h z))) g

theorem rb_perm (g : Equiv.Perm (Fin 5)) (H : Fin 10 → Fin 5) : rb (g ∘ H) = rb H := by
  unfold rb rbP
  simp only [Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem Tdef_perm (g : Equiv.Perm (Fin 5)) (H : Fin 10 → Fin 5) : Tdef (g ∘ H) = Tdef H := by
  unfold Tdef bal
  simp only [Function.comp_apply]
  rw [rb_perm, Kdef_perm, K1def_perm, Bdef_perm]

theorem Vdef_perm (g : Equiv.Perm (Fin 5)) (H : Fin 10 → Fin 5) : Vdef (g ∘ H) = Vdef H := by
  unfold Vdef
  refine Finset.sum_congr rfl fun i _ => ?_
  have : vact (perm i) (g ∘ H) = g ∘ vact (perm i) H := rfl
  rw [this, Tdef_perm]

/-! ### Reduction to restricted growth strings -/

theorem rm_congr {H₁ H₂ : Fin 10 → Fin 5} :
    ∀ k : ℕ, (∀ j : Fin 10, j.val < k → H₁ j = H₂ j) → rm H₁ k = rm H₂ k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := rm_congr k fun j hj => h j (by omega)
    simp only [rm]
    split_ifs with hk
    · rw [ih, h ⟨k, hk⟩ (by simp)]
    · exact ih

theorem rm_mono (H : Fin 10 → Fin 5) {j : ℕ} : ∀ k, j ≤ k → rm H j ≤ rm H k
  | 0, h => by rw [Nat.le_zero.mp h]
  | k + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := rm_mono H (j := j) k (by omega)
      simp only [rm]
      split_ifs <;> omega
    · rw [h]

theorem lt_rm (H : Fin 10 → Fin 5) (j : Fin 10) : (H j).val < rm H (j.val + 1) := by
  simp only [rm, j.isLt, dite_true, Fin.eta]
  omega

theorem exists_rgs_aux (H : Fin 10 → Fin 5) :
    ∀ k ≤ 10, ∃ g : Equiv.Perm (Fin 5), ∀ j : Fin 10, j.val < k → ((g ∘ H) j).val ≤ rm (g ∘ H) j.val
  | 0, _ => ⟨1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨g, hg⟩ := exists_rgs_aux H k (by omega)
    set H' := ⇑g ∘ H with hH'
    set kk : Fin 10 := ⟨k, by omega⟩
    by_cases hle : (H' kk).val ≤ rm H' k
    · refine ⟨g, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact hg j hj
      · have : j = kk := Fin.ext hj
        rw [this]; exact hle
    · push Not at hle
      set m := rm H' k
      have hm5 : m < 5 := by have := (H' kk).isLt; omega
      set m' : Fin 5 := ⟨m, hm5⟩
      refine ⟨Equiv.swap (H' kk) m' * g, ?_⟩
      have hfix : ∀ j : Fin 10, j.val < k → ((Equiv.swap (H' kk) m' * g) ∘ H) j = H' j := by
        intro j hj
        have h1 : (H' j).val < m :=
          lt_of_lt_of_le (lt_rm H' j) (rm_mono H' k (by omega))
        have e : ((Equiv.swap (H' kk) m' * g) ∘ H) j = Equiv.swap (H' kk) m' (H' j) := rfl
        rw [e]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; have := congrArg Fin.val h; omega
        · intro h; have := congrArg Fin.val h; simp only [m'] at this; omega
      have hrm : ∀ j : ℕ, j ≤ k → rm ((Equiv.swap (H' kk) m' * g) ∘ H) j = rm H' j :=
        fun j hj => rm_congr j fun i hi => hfix i (by omega)
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · rw [hfix j hj, hrm j (by omega)]
        exact hg j hj
      · have : j = kk := Fin.ext hj
        rw [this, hrm k le_rfl]
        simp only [Function.comp_apply, Equiv.Perm.coe_mul]
        have : (⇑g (H kk)) = H' kk := rfl
        rw [this, Equiv.swap_apply_left]

theorem exists_rgs (H : Fin 10 → Fin 5) : ∃ g : Equiv.Perm (Fin 5), RGS (⇑g ∘ H) := by
  obtain ⟨g, hg⟩ := exists_rgs_aux H 10 le_rfl
  exact ⟨g, fun j => hg j j.isLt⟩

theorem rgsGo_of (H : Fin 10 → Fin 5) :
    ∀ f k, k + f = 10 → (∀ j : Fin 10, k ≤ j.val → (H j).val ≤ rm H j.val) → rgsGo H f k (rm H k) = true
  | 0, _, _, _ => rfl
  | f + 1, k, hkf, h => by
    have hk : k < 10 := by omega
    simp only [rgsGo, hk, dite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h ⟨k, hk⟩ le_rfl, ?_⟩
    have : max (rm H k) ((H ⟨k, hk⟩).val + 1) = rm H (k + 1) := by
      simp only [rm, hk, dite_true]
    rw [this]
    exact rgsGo_of H f (k + 1) (by omega) fun j hj => h j (by omega)

theorem rgsGo_of_RGS {H : Fin 10 → Fin 5} (h : RGS H) : rgsGo H 10 0 0 = true :=
  rgsGo_of H 10 0 rfl fun j _ => h j

/-- The code of `H 1, …, H 9`. -/
def codeH (H : Fin 10 → Fin 5) : ℕ :=
  (H ⟨1, by omega⟩).val + 5 * (H ⟨2, by omega⟩).val + 25 * (H ⟨3, by omega⟩).val +
    125 * (H ⟨4, by omega⟩).val + 625 * (H ⟨5, by omega⟩).val + 3125 * (H ⟨6, by omega⟩).val +
    15625 * (H ⟨7, by omega⟩).val + 78125 * (H ⟨8, by omega⟩).val + 390625 * (H ⟨9, by omega⟩).val

theorem Hof_codeH (H : Fin 10 → Fin 5) (h0 : H 0 = 0) : Hof (codeH H) = H := by
  funext k
  match k with
  | ⟨0, _⟩ => exact h0.symm
  | ⟨1, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨2, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨3, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨4, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨5, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨6, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨7, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨8, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨9, _⟩ => exact dg_eq _ _ _ (by simp only [codeH]; omega)
  | ⟨k + 10, h⟩ => omega

theorem lemmaC_rgs {H : Fin 10 → Fin 5} (h : RGS H) : Λ₀ ≤ Vdef H := by
  have h0 : H 0 = 0 := by
    have := h 0
    simp only [rm] at this
    exact Fin.ext (by simpa using this)
  have hk : codeH H < 1953125 := by simp only [codeH]; omega
  have hc := allBelow_spec nd_main (codeH H) hk
  rw [checkAt, Hof_codeH H h0, rgsGo_of_RGS h] at hc
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  rw [← Vfast_eq]
  exact hc

/-- **Lemma C** (certificate inequality, NOTES §3 (*), reduced certificate): for every
5-colouring `H` of `K₅`, `Vdef H ≥ Λ₀ > 0`. -/
theorem lemmaC (H : Fin 10 → Fin 5) : Λ₀ ≤ Vdef H := by
  obtain ⟨g, hg⟩ := exists_rgs H
  rw [← Vdef_perm g H]
  exact lemmaC_rgs hg

/-! ### Bounds used in the averaging -/

theorem bound_G (s : Fin 4) (i j : Fin 125) : |GL s i j| ≤ (if s = 3 then M1 else Mσ) := by
  have hb := nd_bounds
  simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩ := hb
  have hk : i.val * 125 + j.val < 15625 := by omega
  rw [← Gfast_eq]
  match s with
  | 0 => have := h0 (i.val * 125 + j.val) (by simp [Garr0]; omega)
         simp only [Gfast]; rw [getElem!_pos Garr0 _ (by simp [Garr0]; omega)]; simpa using this
  | 1 => have := h1 (i.val * 125 + j.val) (by simp [Garr1]; omega)
         simp only [Gfast]; rw [getElem!_pos Garr1 _ (by simp [Garr1]; omega)]; simpa using this
  | 2 => have := h2 (i.val * 125 + j.val) (by simp [Garr2]; omega)
         simp only [Gfast]; rw [getElem!_pos Garr2 _ (by simp [Garr2]; omega)]; simpa using this
  | 3 => have := h3 (i.val * 125 + j.val) (by simp [Garr3]; omega)
         simp only [Gfast]; rw [getElem!_pos Garr3 _ (by simp [Garr3]; omega)]; simpa using this

theorem bound_Y (c t0 t1 t2 t3 t4 t5 : Fin 5) : |Y7 c t0 t1 t2 t3 t4 t5| ≤ My := by
  have hb := nd_bounds
  simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hb
  have hY := hb.2
  have hk : code7 c t0 t1 t2 t3 t4 t5 < 78125 := by simp only [code7]; omega
  have hs : Yarr.size = 78125 := by simp [Yarr]
  unfold Y7
  rw [getElem!_pos Yarr _ (by omega)]
  exact hY _ (by omega)

end Erdos811Gen.C5
