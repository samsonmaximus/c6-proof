/-
**Theorem L5** of `prover/proofs/L5_v3.md` (the exact step): a balanced 6-colouring of `K_{6d+1}`,
`d ≥ 1000`, that has a 3+3 split with at most `10⁻⁵ n²` bad edges contains a rainbow `C₆`.

The statement uses the definitions of `Erdos811/Statement.lean` (`Colouring`, `Balanced`,
`HasRainbowC6`), copied unchanged from `lean/Erdos811/Statement.lean`.
-/
import Erdos811.Statement
import Erdos811.L5.Split
import Erdos811.L5.Walks

open Finset

namespace Erdos811

namespace L5

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {c : V → V → Fin 6} {d : ℕ} {A : Finset (Fin 6)}

/-- Six pairwise distinct values give an injective `Fin 6 → α`. -/
theorem injective_six {α : Type*} (a0 a1 a2 a3 a4 a5 : α)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    Function.Injective ![a0, a1, a2, a3, a4, a5] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; simp_all [eq_comm])

/-- **Step 7 and the assembly of Steps 1–6**, for a symmetric balanced colour function. -/
theorem core (h : SymBal c d) (hn : Fintype.card V = 6 * d + 1) (hd : 1000 ≤ d) (hA : #A = 3)
    (side₀ : V → Bool) (htot : 100000 * btot c A side₀ ≤ 2 * (6 * d + 1) ^ 2) :
    ∃ f : Fin 6 → V, Function.Injective f ∧ Function.Injective (fun i => c (f i) (f (i + 1))) := by
  -- Step 1
  obtain ⟨side, hle, hstab, hX⟩ := exists_stable h hn A side₀
  have htot' : 100000 * btot c A side ≤ 2 * (6 * d + 1) ^ 2 :=
    le_trans (Nat.mul_le_mul_left _ hle) htot
  -- Steps 2–4
  obtain ⟨y, hy, hby⟩ := exists_typical_Y h hn hd hA htot' hX
  obtain ⟨x, hx, hc₀⟩ := exists_A_edge h hn hA hX hy
  -- Step 5
  obtain ⟨a, a', haA, ha'A, haa', hac, ha'c, hW1⟩ := exists_W h hA hX hx (hstab x) hc₀
  have hU0 := U_card_ge h hy haA
  have hU2 : #{v | v ≠ y ∧ side v = false ∧ c y v = a} ≤ d := by
    rw [← h.deg y a]
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv.1, hv.2.2⟩
  have hW2 : #{v | v ≠ x ∧ side v = true ∧ c x v = a'} ≤ d := by
    rw [← h.deg x a']
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv.1, hv.2.2⟩
  have hB : #Aᶜ = 3 := by rw [Finset.card_compl, hA]; rfl
  -- Step 6
  obtain ⟨u, hu, w, hw, q, p, hq, hp, h1, h2, h3, h12, h23, h13, hpx, hqy⟩ :=
    exists_good_walk (A := A) (B := Aᶜ) h hd hB (fun k => Finset.mem_compl)
      {v | v ≠ y ∧ side v = false ∧ c y v = a} {v | v ≠ x ∧ side v = true ∧ c x v = a'}
      (fun u hu => (Finset.mem_filter.mp hu).2.2.1) (fun w hw => (Finset.mem_filter.mp hw).2.2.1)
      (by omega) hU2 hW1 hW2 htot' hx hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
  obtain ⟨huy, hus, hua⟩ := hu
  obtain ⟨hwx, hws, hwa⟩ := hw
  -- Step 7: the hexagon `y u p q w x`
  have hAB : ∀ {k l : Fin 6}, k ∈ A → l ∈ Aᶜ → k ≠ l := by
    intro k l hk hl e
    exact Finset.mem_compl.mp hl (e ▸ hk)
  refine ⟨![y, u, p, q, w, x], ?_, ?_⟩
  · exact injective_six _ _ _ _ _ _ huy.symm (ne_of_side hy hp) (Ne.symm hqy) (ne_of_side hy hws)
      (ne_of_side hy hx) (ne_of_side hus hp) (fun e => h12 (by rw [e])) (ne_of_side hus hws)
      (ne_of_side hus hx) (ne_of_side hq hp).symm (fun e => h23 (by rw [e])) hpx
      (ne_of_side hq hws) (ne_of_side hq hx) hwx
  · have hcol : (fun i => c (![y, u, p, q, w, x] i) (![y, u, p, q, w, x] (i + 1)))
        = ![c y u, c u p, c p q, c q w, c w x, c x y] := by
      funext i
      fin_cases i <;> rfl
    rw [hcol, hua, h.symm p q, h.symm w x, hwa, h.symm x y]
    exact injective_six _ _ _ _ _ _ (hAB haA h1) (hAB haA h2) (hAB haA h3) haa' hac h12 h13
      (hAB ha'A h1).symm (hAB hc₀ h1).symm h23 (hAB ha'A h2).symm (hAB hc₀ h2).symm
      (hAB ha'A h3).symm (hAB hc₀ h3).symm ha'c

end L5

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph of *bad* edges of the split `(X, Xᶜ; A, Aᶜ)`: the edge `uv` is bad if its colour is
in `A` and it crosses (exactly one end in `X`), or its colour is not in `A` and it does not cross.
So the colours of `A` belong inside the sides and the colours of `B = Aᶜ` across. -/
def badGraph (χ : Colouring V) (X : Finset V) (A : Finset (Fin 6)) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, (χ.get u v h ∈ A ↔ ¬ (u ∈ X ↔ v ∈ X))
  symm := ⟨by
    rintro u v ⟨h, hb⟩
    refine ⟨h.symm, ?_⟩
    rw [EdgeLabeling.get_comm, hb]
    tauto⟩
  loopless := ⟨fun v ⟨h, _⟩ => h rfl⟩

instance (χ : Colouring V) (X : Finset V) (A : Finset (Fin 6)) :
    DecidableRel (badGraph χ X A).Adj := fun u v => by
  unfold badGraph; dsimp only; infer_instance

/-- The total colour function of a colouring (value `0` on the diagonal, never used). -/
def colFun (χ : Colouring V) : V → V → Fin 6 := fun u v => if h : u ≠ v then χ.get u v h else 0

omit [Fintype V] in
theorem colFun_of_ne (χ : Colouring V) {u v : V} (h : u ≠ v) : colFun χ u v = χ.get u v h := by
  simp [colFun, h]

omit [Fintype V] in
theorem badGraph_adj (χ : Colouring V) (X : Finset V) (A : Finset (Fin 6)) (u v : V) :
    (badGraph χ X A).Adj u v ↔ ∃ h : u ≠ v, (χ.get u v h ∈ A ↔ ¬ (u ∈ X ↔ v ∈ X)) :=
  Iff.rfl

/-- Exchanging the two sides does not change the bad edges. -/
theorem badGraph_compl (χ : Colouring V) (X : Finset V) (A : Finset (Fin 6)) :
    badGraph χ Xᶜ A = badGraph χ X A := by
  ext u v
  simp only [badGraph_adj, Finset.mem_compl]
  constructor <;> rintro ⟨h, hb⟩ <;> exact ⟨h, by rw [hb]; tauto⟩

/-- Sanity check of the convention on the cyclic colouring of `K₁₃` (`χ13`, colour = circular
distance − 1): with one side empty the bad edges are the edges with colour outside `A`, three
colour classes of 13 edges each. -/
example : #(badGraph χ13 ∅ {0, 1, 2}).edgeFinset = 39 := by decide

/-- Sanity check, `X = {0,…,5}`, `A = {0,1,2}` (distances 1, 2, 3 belong inside): the bad edges
are 3 inside `X` and 6 inside `Xᶜ` with distance ≥ 4, and 12 crossing edges with distance ≤ 3. -/
example : #(badGraph χ13 {0, 1, 2, 3, 4, 5} {0, 1, 2}).edgeFinset = 21 := by decide

theorem colFun_symBal {d : ℕ} {χ : Colouring V} (hχ : Balanced d χ) : L5.SymBal (colFun χ) d := by
  constructor
  · intro u v
    by_cases huv : u = v
    · subst huv; rfl
    · rw [colFun_of_ne χ huv, colFun_of_ne χ (Ne.symm huv)]
      exact EdgeLabeling.get_comm _ _ _
  · intro v k
    rw [← (balanced_iff_card d χ).mp hχ k v]
    refine congrArg _ (Finset.filter_congr fun w _ => ?_)
    constructor
    · rintro ⟨hne, he⟩
      exact ⟨hne.symm, by rw [← colFun_of_ne χ hne.symm]; exact he⟩
    · rintro ⟨hne, he⟩
      exact ⟨hne.symm, by rw [colFun_of_ne χ hne]; exact he⟩

/-- `Σ_v β(v) = 2 · (number of bad edges)`. -/
theorem btot_colFun (χ : Colouring V) (X : Finset V) (A : Finset (Fin 6)) :
    L5.btot (colFun χ) A (fun v => decide (v ∈ X)) = 2 * #(badGraph χ X A).edgeFinset := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  refine congrArg _ (Finset.filter_congr fun w _ => ?_)
  rw [badGraph_adj]
  unfold L5.Bad
  constructor
  · rintro ⟨hne, hb⟩
    rw [colFun_of_ne χ hne.symm] at hb
    refine ⟨hne.symm, ?_⟩
    rw [hb]
    simp
  · rintro ⟨hne, hb⟩
    refine ⟨hne.symm, ?_⟩
    rw [colFun_of_ne χ hne, hb]
    simp

/-- **Theorem L5**, for an arbitrary finite vertex type. -/
theorem L5_general [Nonempty V] {d : ℕ} (hd : 1000 ≤ d) (χ : Colouring V) (hχ : Balanced d χ)
    (X : Finset V) (A : Finset (Fin 6)) (hA : #A = 3)
    (hbad : 100000 * #(badGraph χ X A).edgeFinset ≤ (6 * d + 1) ^ 2) : HasRainbowC6 χ := by
  have hn := hχ.card_eq
  have htot : 100000 * L5.btot (colFun χ) A (fun v => decide (v ∈ X)) ≤ 2 * (6 * d + 1) ^ 2 := by
    rw [btot_colFun]
    linarith
  obtain ⟨f, hf, hcol⟩ := L5.core (colFun_symBal hχ) hn hd hA _ htot
  refine ⟨⟨f, hf⟩, ?_⟩
  have hcc : cycleColour χ ⟨f, hf⟩ = fun i => colFun χ (f i) (f (i + 1)) := by
    funext i
    exact (colFun_of_ne χ (hf.ne (fin6_ne_succ i))).symm
  rw [hcc]
  exact hcol

/-- **Theorem L5** (`prover/proofs/L5_v3.md`).  Let `d ≥ 1000` and let `χ` be a balanced
6-colouring of the edges of `K_{6d+1}`.  If for some vertex set `X` and some set `A` of three
colours the split `(X, Xᶜ; A, Aᶜ)` has at most `10⁻⁵ · (6d+1)²` bad edges, then `χ` contains a
rainbow 6-cycle. -/
theorem L5 {d : ℕ} (hd : 1000 ≤ d) (χ : Colouring (Fin (6 * d + 1))) (hχ : Balanced d χ)
    (X : Finset (Fin (6 * d + 1))) (A : Finset (Fin 6)) (hA : #A = 3)
    (hbad : 100000 * #(badGraph χ X A).edgeFinset ≤ (6 * d + 1) ^ 2) : HasRainbowC6 χ :=
  L5_general hd χ hχ X A hA hbad

/-- Theorem L5 with the bound on the number of bad edges written over the reals:
`Z ≤ ζ₀ n²` with `ζ₀ = 10⁻⁵` and `n = 6d + 1`. -/
theorem L5_real {d : ℕ} (hd : 1000 ≤ d) (χ : Colouring (Fin (6 * d + 1))) (hχ : Balanced d χ)
    (X : Finset (Fin (6 * d + 1))) (A : Finset (Fin 6)) (hA : #A = 3)
    (hbad : ((#(badGraph χ X A).edgeFinset : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) * ((6 * d + 1 : ℕ) : ℝ) ^ 2) :
    HasRainbowC6 χ := by
  refine L5 hd χ hχ X A hA ?_
  have h1 : (100000 : ℝ) * ((#(badGraph χ X A).edgeFinset : ℕ) : ℝ) ≤ ((6 * d + 1 : ℕ) : ℝ) ^ 2 := by
    linarith
  exact_mod_cast h1

/-- Contrapositive form: in a balanced colouring of `K_{6d+1}`, `d ≥ 1000`, without a rainbow
6-cycle, every 3+3 split has more than `10⁻⁵ n²` bad edges. -/
theorem L5_contrapositive {d : ℕ} (hd : 1000 ≤ d) (χ : Colouring (Fin (6 * d + 1)))
    (hχ : Balanced d χ) (hno : ¬ HasRainbowC6 χ) (X : Finset (Fin (6 * d + 1)))
    (A : Finset (Fin 6)) (hA : #A = 3) :
    (6 * d + 1) ^ 2 < 100000 * #(badGraph χ X A).edgeFinset := by
  by_contra hcon
  exact hno (L5 hd χ hχ X A hA (not_lt.mp hcon))

end Erdos811
