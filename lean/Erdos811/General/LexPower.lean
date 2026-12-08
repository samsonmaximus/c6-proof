/-
Lexicographic powers of a seed colouring (lane L-LEANK4), after Clemen–Wagner (arXiv:2303.15476) and
Axenovich–Clemen (arXiv:2209.13867).

A *seed* is a symmetric colouring `σ : Fin n₀ → Fin n₀ → Fin m` of `K_{n₀}` (the diagonal is ignored).
Given a colouring `χ` of `K_W`, the lexicographic product `lexCol σ χ` colours `K_{Fin n₀ × W}`:
two vertices with different first coordinates get the seed colour of the first coordinates, two
vertices with the same first coordinate get the `χ`-colour of the second coordinates. Iterating
`k` times from `K_1` gives the `k`-th lexicographic power of `σ` (the first coordinate is the most
significant one: the colour of `x ≠ y` is `σ(x_i, y_i)` at the first coordinate `i` where they differ).

* `balanced_lexCol`: if every seed colour is `d₀`-regular and `χ` is `d`-balanced, then `lexCol σ χ`
  is `(d₀ |W| + d)`-balanced.
* `not_hasRainbow_lexCol`: if the seed has no rainbow `K_q` (`SeedNoRainbow q σ`) and `χ` has no
  rainbow `K_q`, then neither has `lexCol σ χ`.
* `not_inAnswerSetWith_of_seed`: a seed `m`-colouring of `K_{m d₀ + 1}` (`d₀ ≥ 1`) with every colour
  `d₀`-regular and no rainbow `K_q` gives `¬ InAnswerSetWith (⊤ : SimpleGraph (Fin q)) m`.
-/
import Erdos811.General.Basic

open Finset SimpleGraph

namespace Erdos811Gen

namespace Lex

variable {n₀ m : ℕ}

/-- The seed `σ` has no rainbow `K_q`: for every injective `a : Fin q → Fin n₀` two distinct
edges of `K_q` get the same seed colour. -/
def SeedNoRainbow (q : ℕ) (σ : Fin n₀ → Fin n₀ → Fin m) : Prop :=
  ∀ a : Fin q → Fin n₀, Function.Injective a →
    ∃ u v u' v' : Fin q, u ≠ v ∧ u' ≠ v' ∧ s(u, v) ≠ s(u', v') ∧ σ (a u) (a v) = σ (a u') (a v')

/-- The set `s` spans a rainbow clique in the seed `σ`. Decidable; used to state finite seed checks. -/
def RainbowSet (σ : Fin n₀ → Fin n₀ → Fin m) (s : Finset (Fin n₀)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ x' ∈ s, ∀ y' ∈ s, x ≠ y → x' ≠ y' → σ x y = σ x' y' → s(x, y) = s(x', y')

instance (σ : Fin n₀ → Fin n₀ → Fin m) (s : Finset (Fin n₀)) : Decidable (RainbowSet σ s) := by
  unfold RainbowSet; infer_instance

/-- A seed check over all `q`-subsets gives `SeedNoRainbow`. -/
theorem seedNoRainbow_of_forall_powersetCard {q : ℕ} {σ : Fin n₀ → Fin n₀ → Fin m}
    (h : ∀ s ∈ (univ : Finset (Fin n₀)).powersetCard q, ¬ RainbowSet σ s) : SeedNoRainbow q σ := by
  intro a ha
  have hs : univ.image a ∈ (univ : Finset (Fin n₀)).powersetCard q := by
    rw [mem_powersetCard, card_image_of_injective _ ha, card_univ, Fintype.card_fin]
    exact ⟨subset_univ _, rfl⟩
  have h' := h _ hs
  unfold RainbowSet at h'
  push_neg at h'
  obtain ⟨x, hx, y, hy, x', hx', y', hy', hxy, hxy', hc, hne⟩ := h'
  simp only [mem_image, mem_univ, true_and] at hx hy hx' hy'
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨u', rfl⟩ := hx'
  obtain ⟨v', rfl⟩ := hy'
  refine ⟨u, v, u', v', fun h => hxy (h ▸ rfl), fun h => hxy' (h ▸ rfl), fun h => hne ?_, hc⟩
  have := congrArg (Sym2.map a) h
  simpa only [Sym2.map_mk] using this

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The lexicographic product of the seed `σ` with a colouring `χ` of `K_W`. -/
def lexCol (σ : Fin n₀ → Fin n₀ → Fin m) (hσ : ∀ a b, σ a b = σ b a)
    (χ : TopEdgeLabeling W (Fin m)) : TopEdgeLabeling (Fin n₀ × W) (Fin m) :=
  EdgeLabeling.mk
    (fun p q h => if hq : p.1 = q.1 then
        χ.get p.2 q.2 (fun h2 => ((top_adj _ _).mp h) (Prod.ext hq h2)) else σ p.1 q.1)
    (by
      intro p q h
      by_cases hq : p.1 = q.1
      · rw [dif_pos hq, dif_pos hq.symm]
        exact EdgeLabeling.get_comm _ _ _
      · rw [dif_neg hq, dif_neg (Ne.symm hq)]
        exact hσ _ _)

variable {σ : Fin n₀ → Fin n₀ → Fin m} {hσ : ∀ a b, σ a b = σ b a}

omit [Fintype W] [DecidableEq W] in
theorem lexCol_get_of_eq (χ : TopEdgeLabeling W (Fin m)) {p q : Fin n₀ × W} (h : p ≠ q)
    (hq : p.1 = q.1) :
    (lexCol σ hσ χ).get p q h = χ.get p.2 q.2 (fun h2 => h (Prod.ext hq h2)) := by
  rw [lexCol, EdgeLabeling.get_mk]
  exact dif_pos hq

omit [Fintype W] [DecidableEq W] in
theorem lexCol_get_of_ne (χ : TopEdgeLabeling W (Fin m)) {p q : Fin n₀ × W} (h : p ≠ q)
    (hq : p.1 ≠ q.1) : (lexCol σ hσ χ).get p q h = σ p.1 q.1 := by
  rw [lexCol, EdgeLabeling.get_mk]
  exact dif_neg hq

omit [DecidableEq W] in
theorem card_filter_prod (P : Fin n₀ × W → Prop) [DecidablePred P] :
    #{w : Fin n₀ × W | P w} = ∑ b : Fin n₀, #{y : W | P (b, y)} := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

/-- **Balance of the lexicographic product.** -/
theorem balanced_lexCol {d₀ d d' : ℕ}
    (hreg : ∀ (a : Fin n₀) (c : Fin m), #{b | b ≠ a ∧ σ a b = c} = d₀)
    {χ : TopEdgeLabeling W (Fin m)} (hχ : Balanced d χ)
    (hd' : d' = d₀ * Fintype.card W + d) : Balanced d' (lexCol σ hσ χ) := by
  rw [balanced_iff_card] at hχ ⊢
  rintro c ⟨a, x⟩
  rw [card_filter_prod, ← Finset.add_sum_erase _ _ (mem_univ a)]
  have h1 : #{y : W | ∃ h : (a, x) ≠ (a, y), (lexCol σ hσ χ).get (a, x) (a, y) h = c} = d := by
    rw [← hχ c x]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, hc⟩
      refine ⟨fun hxy => h (by rw [hxy]), ?_⟩
      rwa [lexCol_get_of_eq _ h rfl] at hc
    · rintro ⟨h, hc⟩
      have h' : (a, x) ≠ (a, y) := fun h' => h (congrArg Prod.snd h')
      refine ⟨h', ?_⟩
      rw [lexCol_get_of_eq _ h' rfl]
      exact hc
  have h2 : ∀ b ∈ univ.erase a,
      #{y : W | ∃ h : (a, x) ≠ (b, y), (lexCol σ hσ χ).get (a, x) (b, y) h = c} =
        if σ a b = c then Fintype.card W else 0 := by
    intro b hb
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    split_ifs with hs
    · rw [filter_true_of_mem, card_univ]
      intro y _
      have h' : (a, x) ≠ (b, y) := fun h => hab (congrArg Prod.fst h)
      exact ⟨h', by rw [lexCol_get_of_ne _ h' hab]; exact hs⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro y _ ⟨h, hc⟩
      rw [lexCol_get_of_ne _ h hab] at hc
      exact hs hc
  rw [h1, sum_congr rfl h2, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  have h3 : #(filter (fun b => σ a b = c) (univ.erase a)) = d₀ := by
    rw [← hreg a c]
    congr 1
    ext b
    simp
  rw [h3, hd']
  ring

omit [Fintype W] [DecidableEq W] in
/-- **No rainbow clique in the lexicographic product.** -/
theorem not_hasRainbow_lexCol {q : ℕ} (hseed : SeedNoRainbow q σ) {χ : TopEdgeLabeling W (Fin m)}
    (hχ : ¬ HasRainbow (⊤ : SimpleGraph (Fin q)) χ) :
    ¬ HasRainbow (⊤ : SimpleGraph (Fin q)) (lexCol σ hσ χ) := by
  rintro ⟨f, hf⟩
  by_cases hinj : Function.Injective fun i => (f i).1
  · -- all first coordinates distinct: a seed clique
    obtain ⟨u, v, u', v', huv, hu'v', hne, hs⟩ := hseed _ hinj
    refine hne (hf huv hu'v' ?_)
    rw [lexCol_get_of_ne _ _ (hinj.ne huv), lexCol_get_of_ne _ _ (hinj.ne hu'v')]
    exact hs
  · obtain ⟨i, j, hij_eq, hij⟩ : ∃ i j, (f i).1 = (f j).1 ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, h, h'⟩ := hinj
      exact ⟨i, j, h, h'⟩
    by_cases hl : ∃ l, (f l).1 ≠ (f i).1
    · -- `i, j` in one block, `l` outside it: `l i` and `l j` get the same colour
      obtain ⟨l, hl⟩ := hl
      have hli : l ≠ i := fun h => hl (h ▸ rfl)
      have hlj : l ≠ j := fun h => hl (h ▸ hij_eq.symm)
      have hl' : (f l).1 ≠ (f j).1 := hij_eq ▸ hl
      have := hf (u := l) (v := i) (u' := l) (v' := j) hli hlj
        (by rw [lexCol_get_of_ne _ _ hl, lexCol_get_of_ne _ _ hl', hij_eq])
      rw [Sym2.congr_right] at this
      exact hij this
    · -- all in one block: a rainbow clique in `χ`
      push_neg at hl
      apply hχ
      refine ⟨⟨fun l => (f l).2,
        fun l l' h => f.injective (Prod.ext ((hl l).trans (hl l').symm) h)⟩, ?_⟩
      intro u v u' v' h h' hc
      apply hf h h'
      rw [lexCol_get_of_eq _ _ ((hl u).trans (hl v).symm),
        lexCol_get_of_eq _ _ ((hl u').trans (hl v').symm)]
      exact hc

section transport

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

theorem balanced_pullback_equiv {m d : ℕ} {χ : TopEdgeLabeling V (Fin m)} (e : V' ≃ V)
    (h : Balanced d χ) : Balanced d (χ.pullback e.toEmbedding) := by
  rw [balanced_iff_card] at h ⊢
  intro c v
  rw [← h c (e v)]
  apply Finset.card_equiv e
  intro w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨e.injective.ne h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨fun h' => h (h' ▸ rfl), hc⟩

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
theorem hasRainbow_of_pullback_equiv {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {K : Type*} {χ : TopEdgeLabeling V K} (e : V' ≃ V)
    (h : HasRainbow G (χ.pullback e.toEmbedding)) : HasRainbow G χ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans e.toEmbedding, fun u v u' v' h h' hc => hf h h' hc⟩

end transport

/-- Degrees of the lexicographic powers: `d_0 = 0`, `d_{k+1} = d₀ (m d_k + 1) + d_k`, so that
`m d_k + 1 = (m d₀ + 1)^k`. -/
def dseq (m d₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d₀ * (m * dseq m d₀ k + 1) + dseq m d₀ k

theorem mul_dseq_add_one (m d₀ k : ℕ) : m * dseq m d₀ k + 1 = (m * d₀ + 1) ^ k := by
  induction k with
  | zero => simp [dseq]
  | succ k ih => rw [dseq, pow_succ, ← ih]; ring

theorem le_dseq {m d₀ : ℕ} (hd₀ : 0 < d₀) (k : ℕ) : k ≤ dseq m d₀ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [dseq]
    have : 1 ≤ d₀ * (m * dseq m d₀ k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

/-- **The lexicographic powers.** For every `k` the `k`-th lexicographic power of the seed, transported
to `Fin (m d_k + 1)`, is a balanced `m`-colouring with no rainbow `K_q`. -/
theorem exists_lexPower {q d₀ : ℕ} (σ : Fin (m * d₀ + 1) → Fin (m * d₀ + 1) → Fin m)
    (hσ : ∀ a b, σ a b = σ b a)
    (hreg : ∀ (a : Fin (m * d₀ + 1)) (c : Fin m), #{b | b ≠ a ∧ σ a b = c} = d₀)
    (hseed : SeedNoRainbow q σ) (hq : 2 ≤ q) (k : ℕ) :
    ∃ χ : TopEdgeLabeling (Fin (m * dseq m d₀ k + 1)) (Fin m),
      Balanced (dseq m d₀ k) χ ∧ ¬ HasRainbow (⊤ : SimpleGraph (Fin q)) χ := by
  induction k with
  | zero =>
    have hsub : ∀ v w : Fin (m * dseq m d₀ 0 + 1), v = w := fun v w => Fin.ext (by
      have := v.isLt; have := w.isLt; simp only [dseq, mul_zero, zero_add] at *; omega)
    refine ⟨EdgeLabeling.mk (fun _ _ _ => σ ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
      (fun _ _ _ => rfl), ?_, ?_⟩
    · rw [balanced_iff_card]
      intro c v
      refine Eq.trans (card_eq_zero.mpr ?_) (rfl : 0 = dseq m d₀ 0)
      rw [filter_eq_empty_iff]
      rintro w _ ⟨h, _⟩
      exact h (hsub v w)
    · rintro ⟨f, _⟩
      have := f.injective (hsub (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
      simp [Fin.ext_iff] at this
  | succ k ih =>
    obtain ⟨χ, hb, hr⟩ := ih
    have hn : m * dseq m d₀ (k + 1) + 1 = (m * d₀ + 1) * (m * dseq m d₀ k + 1) := by
      rw [dseq]; ring
    let e : Fin (m * dseq m d₀ (k + 1) + 1) ≃ Fin (m * d₀ + 1) × Fin (m * dseq m d₀ k + 1) :=
      (finCongr hn).trans finProdFinEquiv.symm
    refine ⟨(lexCol σ hσ χ).pullback e.toEmbedding, ?_, ?_⟩
    · exact balanced_pullback_equiv e
        (balanced_lexCol hreg hb (by rw [Fintype.card_fin, dseq]))
    · exact fun h => not_hasRainbow_lexCol hseed hr (hasRainbow_of_pullback_equiv e h)

/-- **A lexicographic seed refutes the answer-set property.** -/
theorem not_inAnswerSetWith_of_seed {q d₀ : ℕ} (hd₀ : 0 < d₀) (hq : 2 ≤ q)
    (σ : Fin (m * d₀ + 1) → Fin (m * d₀ + 1) → Fin m) (hσ : ∀ a b, σ a b = σ b a)
    (hreg : ∀ (a : Fin (m * d₀ + 1)) (c : Fin m), #{b | b ≠ a ∧ σ a b = c} = d₀)
    (hseed : SeedNoRainbow q σ) :
    ¬ InAnswerSetWith (⊤ : SimpleGraph (Fin q)) m := by
  rintro ⟨D, hD⟩
  obtain ⟨χ, hb, hr⟩ := exists_lexPower σ hσ hreg hseed hq D
  exact hr (hD _ (le_dseq hd₀ D) χ hb)

end Lex

end Erdos811Gen
