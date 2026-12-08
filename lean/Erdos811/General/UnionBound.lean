/-
The finite union bound (lane L-LEANFAM; finite form of FRAMEWORK Thm 2.6).

Count the embeddings `f : β ↪ V` of the vertex set of `H` into `K_n`. For two distinct edges `e₁`, `e₂` of
`H`, pick an end `w` of `e₂` not on `e₁` and let `z` be the other end of `e₂`. Group the embeddings by their
values off `w`. In a group, the colour of `f(e₁)` and the vertex `f(z)` are fixed, so `f(e₁)`, `f(e₂)` have
the same colour for at most `d` members of the group (`f(w)` must be one of the `d` neighbours of `f(z)` in
that colour), while every group has at least `n + 1 - v(H)` members (`f(w)` may be any vertex outside the
image of the other vertices). Hence at most a fraction `d / (n + 1 - v(H))` of all embeddings make
`e₁, e₂` monochromatic, and the union bound over the `C(e(H), 2)` pairs gives a rainbow copy as soon as
`C(e(H), 2) · d < n + 1 - v(H)`. With `n = m d + 1` and `m > C(e(H), 2)` this holds for `d ≥ v(H)`.

* `mul_card_mono_le`: the fibre count for one pair of edges.
* `hasRainbow_of_choose_two_mul_lt`: the union bound for one colouring.
* `inAnswerSetWith_of_choose_two_lt`: **if `m > C(e(H), 2)` then for all `d ≥ v(H)` every balanced
  `m`-colouring of `K_{m d + 1}` contains a rainbow `H`.**
* `inAnswerSet_of_peelsTo_of_choose_two_lt`: with the 2-core reduction: if `G` peels to `H` and
  `e(G) > C(e(H), 2)` then `G ∈ 𝒜`.
-/
import Erdos811.General.Pendant

open Finset SimpleGraph

namespace Erdos811Gen

variable {β : Type*} [Fintype β] [DecidableEq β]
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type*}

set_option linter.unusedSectionVars false

theorem pairCol_eq_some (χ : TopEdgeLabeling V K) {x y : V} {c : K} :
    pairCol χ x y = some c ↔ ∃ h : x ≠ y, χ.get x y h = c := by
  by_cases h : x = y
  · subst h
    simp [pairCol]
  · rw [pairCol_of_ne χ h, Option.some.injEq]
    exact ⟨fun hc => ⟨h, hc⟩, fun ⟨_, hc⟩ => hc⟩

/-- The colour of `f(e)` only depends on the values of `f` at the ends of `e`. -/
theorem edgeCol_congr (χ : TopEdgeLabeling V K) {f g : β → V} {e : Sym2 β}
    (h : ∀ x ∈ e, f x = g x) : edgeCol χ f e = edgeCol χ g e := by
  induction e using Sym2.ind with | h a b => ?_
  simp only [edgeCol_mk, h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)]

/-- `f` with the image of `w` replaced by a vertex `y` outside the image of the other vertices. -/
def updateEmb (f : β ↪ V) (w : β) (y : V) (hy : ∀ x, x ≠ w → f x ≠ y) : β ↪ V :=
  ⟨Function.update f w y, by
    intro a b hab
    by_cases ha : a = w
    · by_cases hb : b = w
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab.symm (hy b hb)
    · by_cases hb : b = w
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab (hy a ha)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact f.injective hab⟩

theorem updateEmb_apply_self (f : β ↪ V) (w : β) (y : V) (hy) : updateEmb f w y hy w = y :=
  show Function.update f w y w = y from Function.update_self w y f

theorem updateEmb_apply_of_ne (f : β ↪ V) {w x : β} (hx : x ≠ w) (y : V) (hy) :
    updateEmb f w y hy x = f x :=
  show Function.update f w y x = f x from Function.update_of_ne hx y f

/-- **Fibre count.** Let `e₁` be a non-loop and `z ≠ w` with `w ∉ e₁`. In a balanced colouring, the
embeddings `f` for which `f(e₁)` and `f(zw)` have the same colour are at most a fraction
`d / (n + 1 - v)` of all embeddings. -/
theorem mul_card_mono_le {m d : ℕ} {χ : TopEdgeLabeling V (Fin m)} (hχ : Balanced d χ)
    {e₁ : Sym2 β} (he₁ : ¬ e₁.IsDiag) {z w : β} (hzw : z ≠ w) (hw : w ∉ e₁) :
    (Fintype.card V + 1 - Fintype.card β) *
        #(univ.filter fun f : β ↪ V => edgeCol χ f e₁ = edgeCol χ f s(z, w)) ≤
      d * Fintype.card (β ↪ V) := by
  set n := Fintype.card V
  set k := Fintype.card β
  let π : (β ↪ V) → (β → Option V) := fun f x => if x = w then none else some (f x)
  have hπ : ∀ f f' : β ↪ V, π f = π f' → ∀ x, x ≠ w → f x = f' x := by
    intro f f' h x hx
    have := congrFun h x
    simpa [π, hx] using this
  have hπext : ∀ f f' : β ↪ V, π f = π f' → f w = f' w → f = f' := by
    intro f f' h hw'
    ext x
    by_cases hx : x = w
    · rw [hx, hw']
    · exact hπ f f' h x hx
  set Bad := univ.filter fun f : β ↪ V => edgeCol χ f e₁ = edgeCol χ f s(z, w) with hBad
  -- the bad part of a fibre has at most `d` elements
  have hB : #Bad ≤ d * #(Bad.image π) := by
    apply card_le_mul_card_image
    intro t ht
    obtain ⟨f₀, -, rfl⟩ := mem_image.mp ht
    obtain ⟨c, hc⟩ : ∃ c, edgeCol χ f₀ e₁ = some c := by
      induction e₁ using Sym2.ind with | h a b => ?_
      have hab : a ≠ b := fun h => he₁ (Sym2.mk_isDiag_iff.mpr h)
      exact ⟨_, pairCol_of_ne χ (f₀.injective.ne hab)⟩
    set N : Finset V := {y : V | ∃ h : f₀ z ≠ y, χ.get (f₀ z) y h = c} with hN
    have hNc : #N = d := (balanced_iff_card d χ).mp hχ c (f₀ z)
    rw [← hNc]
    apply card_le_card_of_injOn (fun f : β ↪ V => f w)
    · intro f hf
      simp only [coe_filter, Set.mem_ofPred_eq, hBad, mem_filter, mem_univ, true_and] at hf
      obtain ⟨hbad, hfib⟩ := hf
      have h1 : edgeCol χ f e₁ = edgeCol χ f₀ e₁ :=
        edgeCol_congr χ fun x hx => hπ f f₀ hfib x (fun h => hw (h ▸ hx))
      have hz : f z = f₀ z := hπ f f₀ hfib z hzw
      rw [h1, hc, edgeCol_mk, hz, eq_comm, pairCol_eq_some] at hbad
      simpa [hN] using hbad
    · intro f hf f' hf' hff'
      simp only [coe_filter, Set.mem_ofPred_eq, hBad, mem_filter, mem_univ, true_and] at hf hf'
      exact hπext f f' (hf.2.trans hf'.2.symm) hff'
  have hI : #(Bad.image π) ≤ #((univ : Finset (β ↪ V)).image π) :=
    card_le_card (image_subset_image (filter_subset _ _))
  -- every fibre has at least `n + 1 - k` elements
  have hU : (n + 1 - k) * #((univ : Finset (β ↪ V)).image π) ≤ #(univ : Finset (β ↪ V)) := by
    apply mul_card_image_le_card
    intro t ht
    obtain ⟨f₀, -, rfl⟩ := mem_image.mp ht
    set U := (univ.erase w).image f₀ with hU
    have hUc : #U ≤ k - 1 := by
      calc #U ≤ #(univ.erase w) := card_image_le
        _ = k - 1 := by rw [card_erase_of_mem (mem_univ w), card_univ]
    have hk : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨w⟩
    have hsub : Uᶜ ⊆ ((univ : Finset (β ↪ V)).filter fun f => π f = π f₀).image fun f => f w := by
      intro y hy
      have hy' : ∀ x, x ≠ w → f₀ x ≠ y := by
        intro x hx hxy
        exact mem_compl.mp hy (mem_image.mpr ⟨x, mem_erase.mpr ⟨hx, mem_univ x⟩, hxy⟩)
      refine mem_image.mpr ⟨updateEmb f₀ w y hy', ?_, updateEmb_apply_self _ _ _ _⟩
      simp only [mem_filter, mem_univ, true_and]
      funext x
      by_cases hx : x = w
      · simp [π, hx]
      · simp only [π, hx, ite_false, updateEmb_apply_of_ne f₀ hx]
    calc n + 1 - k ≤ #Uᶜ := by rw [card_compl]; omega
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
  rw [card_univ] at hU
  calc (n + 1 - k) * #Bad ≤ (n + 1 - k) * (d * #((univ : Finset (β ↪ V)).image π)) :=
        Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul_left d hI))
    _ = d * ((n + 1 - k) * #((univ : Finset (β ↪ V)).image π)) := by ring
    _ ≤ d * Fintype.card (β ↪ V) := Nat.mul_le_mul_left d hU

/-- The fibre count for two distinct edges. -/
theorem mul_card_mono_le' {m d : ℕ} {χ : TopEdgeLabeling V (Fin m)} (hχ : Balanced d χ)
    {e₁ e₂ : Sym2 β} (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) :
    (Fintype.card V + 1 - Fintype.card β) *
        #(univ.filter fun f : β ↪ V => edgeCol χ f e₁ = edgeCol χ f e₂) ≤
      d * Fintype.card (β ↪ V) := by
  induction e₂ using Sym2.ind with | h p q => ?_
  have hpq : p ≠ q := fun h => he₂ (Sym2.mk_isDiag_iff.mpr h)
  by_cases hp : p ∈ e₁
  · by_cases hq : q ∈ e₁
    · exact absurd ((Sym2.mem_and_mem_iff hpq).mp ⟨hp, hq⟩) hne
    · exact mul_card_mono_le hχ he₁ hpq hq
  · rw [Sym2.eq_swap]
    exact mul_card_mono_le hχ he₁ (Ne.symm hpq) hp

/-- **Union bound (one colouring).** If `χ` is a balanced colouring of `K_n` with `v(H) ≤ n` and
`C(e(H), 2) · d + v(H) < n + 1`, then `χ` contains a rainbow copy of `H`. -/
theorem hasRainbow_of_choose_two_mul_lt (H : SimpleGraph β) [DecidableRel H.Adj] {m d : ℕ}
    {χ : TopEdgeLabeling V (Fin m)} (hχ : Balanced d χ) (hβ : Fintype.card β ≤ Fintype.card V)
    (h : (#H.edgeFinset).choose 2 * d + Fintype.card β < Fintype.card V + 1) : HasRainbow H χ := by
  set n := Fintype.card V
  set k := Fintype.card β
  set P := H.edgeFinset.powersetCard 2
  let bad : Finset (Sym2 β) → Finset (β ↪ V) := fun s =>
    univ.filter fun f => ∃ e₁ ∈ s, ∃ e₂ ∈ s, e₁ ≠ e₂ ∧ edgeCol χ f e₁ = edgeCol χ f e₂
  have hbad : ∀ s ∈ P, (n + 1 - k) * #(bad s) ≤ d * Fintype.card (β ↪ V) := by
    intro s hs
    obtain ⟨hsE, hs2⟩ := mem_powersetCard.mp hs
    obtain ⟨e₁, e₂, hne, rfl⟩ := card_eq_two.mp hs2
    have h1 : e₁ ∈ H.edgeSet := H.mem_edgeFinset.mp (hsE (by simp))
    have h2 : e₂ ∈ H.edgeSet := H.mem_edgeFinset.mp (hsE (by simp))
    have hsub : bad {e₁, e₂} ⊆ univ.filter fun f : β ↪ V => edgeCol χ f e₁ = edgeCol χ f e₂ := by
      intro f hf
      simp only [bad, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
      obtain ⟨a, ha, b, hb, hab, hc⟩ := hf
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hc
      · exact hc.symm
      · exact absurd rfl hab
    exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
      (mul_card_mono_le' hχ (H.not_isDiag_of_mem_edgeSet h1) (H.not_isDiag_of_mem_edgeSet h2) hne)
  -- every non-rainbow embedding is bad for some pair of edges
  have hcover : ∀ f : β ↪ V, ¬ IsRainbowCopy H χ f → f ∈ P.biUnion bad := by
    intro f hf
    rw [isRainbowCopy_iff_injOn] at hf
    simp only [Set.InjOn, not_forall] at hf
    obtain ⟨e₁, he₁, e₂, he₂, hc, hne⟩ := hf
    refine mem_biUnion.mpr ⟨{e₁, e₂}, ?_, ?_⟩
    · refine mem_powersetCard.mpr ⟨?_, card_pair hne⟩
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> exact H.mem_edgeFinset.mpr ‹_›
    · simp only [bad, mem_filter, mem_univ, true_and]
      exact ⟨e₁, by simp, e₂, by simp, hne, hc⟩
  have hpos : 0 < Fintype.card (β ↪ V) :=
    Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le hβ)
  have hsum : (n + 1 - k) * #(P.biUnion bad) ≤ #P * (d * Fintype.card (β ↪ V)) := by
    calc (n + 1 - k) * #(P.biUnion bad) ≤ (n + 1 - k) * ∑ s ∈ P, #(bad s) :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ s ∈ P, (n + 1 - k) * #(bad s) := by rw [Finset.mul_sum]
      _ ≤ ∑ _s ∈ P, d * Fintype.card (β ↪ V) := sum_le_sum hbad
      _ = #P * (d * Fintype.card (β ↪ V)) := by rw [sum_const, smul_eq_mul]
  have hP : #P = (#H.edgeFinset).choose 2 := card_powersetCard 2 _
  have hlt : #(P.biUnion bad) < Fintype.card (β ↪ V) := by
    by_contra hge
    push Not at hge
    have h' : #P * d < n + 1 - k := by rw [hP]; omega
    have := Nat.mul_le_mul_left (n + 1 - k) hge
    have h'' : (n + 1 - k) * Fintype.card (β ↪ V) > #P * d * Fintype.card (β ↪ V) :=
      Nat.mul_lt_mul_of_pos_right h' hpos
    nlinarith
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card (s := P.biUnion bad)
    (t := univ) (by rwa [card_univ])
  by_contra hno
  exact hf (hcover f fun hr => hno ⟨f, hr⟩)

/-- **Many colours (finite form of FRAMEWORK Thm 2.6).** If `m > C(e(H), 2)`, then for every `d ≥ v(H)`
every balanced `m`-colouring of `K_{m d + 1}` contains a rainbow copy of `H`. (The finite error term:
the union bound needs `C(e(H), 2) · d < m d + 2 - v(H)`, which uses `m ≥ C(e(H), 2) + 1` and `d ≥ v(H)`.) -/
theorem inAnswerSetWith_of_choose_two_lt (H : SimpleGraph β) [DecidableRel H.Adj] {m : ℕ}
    (hm : (#H.edgeFinset).choose 2 < m) : InAnswerSetWith H m := by
  refine ⟨Fintype.card β, fun d hd χ hχ => ?_⟩
  have h1 := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hm)
  rw [Nat.succ_mul] at h1
  have h2 : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
  apply hasRainbow_of_choose_two_mul_lt H hχ
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; omega

/-- **2-core reduction plus union bound.** If `G` peels to `H` (e.g. `H` = the 2-core of `G` plus isolated
vertices) and `e(G) > C(e(H), 2)`, then `G ∈ 𝒜`. -/
theorem inAnswerSet_of_peelsTo_of_choose_two_lt {α : Type*} [Fintype α] [DecidableEq α]
    {H G : SimpleGraph α} [DecidableRel H.Adj] [DecidableRel G.Adj] (hP : PeelsTo H G)
    (h : (#H.edgeFinset).choose 2 < #G.edgeFinset) : InAnswerSet G :=
  inAnswerSet_of_peelsTo hP (inAnswerSetWith_of_choose_two_lt H h)

end Erdos811Gen
