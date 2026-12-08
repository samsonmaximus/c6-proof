/-
Symmetries (paper Lemma 4.5, `lem:sym`), renaming of averaging functionals (paper Lemma 6.1,
`lem:Gsym`), monotonicity of covering in the depth, and the set `𝒢*` of paper Theorem 6.2
(`thm:main-avg`).  Moved into the project from the scratch files of referee REF_50
(`prover/lanes/REF_50/Check1.lean`, `Check2.lean`, `Check3.lean`), items 1–3 of its list "Lemmas
still needed to derive `Qdet 𝒢*`".

For a colour permutation `π` and a family `J`, `π J` is `(fun w => π ∘ w) '' J` (paper §4.2:
"`πJ = {π∘w : w ∈ J}`").  The action of `Γ = S₆ × ℤ₂` on ordered pairs and the support identity
`supp (γ(u,v)) = γ (supp D_uv)` are in `Erdos811/Census/Bridge.lean`.
-/
import Erdos811.ThmA.Inputs

open MeasureTheory

namespace Erdos811

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Covering is monotone in the depth -/

/-- A `d`-covering family is `d'`-covering for every `d' ≤ d`. -/
theorem Covering.mono {J : Set (Ω → Fin 6)} {d d' : ℕ} (h : d' ≤ d) (hJ : Covering μ d J) :
    Covering μ d' J :=
  fun n hn P hP σ hσ a => hJ n (hn.trans h) P hP σ hσ a

/-! ### Lemma 4.5 (`lem:sym`), the colour part -/

section Sym
variable (π : Equiv.Perm (Fin 6))

/-- Paper Lemma 4.5: the table of `(π∘p, π∘q)` is the table of `(p,q)` with renamed cells. -/
theorem table_perm (p q : Ω → Fin 6) (a b : Fin 6) :
    table μ (π ∘ p) (π ∘ q) (π a) (π b) = table μ p q a b := by
  unfold table; congr 1; ext x; simp

/-- The same, read at the cell `(a, b)`: `D_{πp,πq}(a,b) = D_pq(π⁻¹a, π⁻¹b)`. -/
theorem table_perm' (p q : Ω → Fin 6) (a b : Fin 6) :
    table μ (π ∘ p) (π ∘ q) a b = table μ p q (π.symm a) (π.symm b) := by
  rw [← table_perm π p q, π.apply_symm_apply, π.apply_symm_apply]

/-- Paper Lemma 4.5: "the two pairs have the same agreement". -/
theorem agr_perm (p q : Ω → Fin 6) : agr μ (π ∘ p) (π ∘ q) = agr μ p q := by
  unfold agr; congr 1; ext x; simp

theorem agr_comm (p q : Ω → Fin 6) : agr μ p q = agr μ q p := by
  unfold agr; congr 1; ext x; exact eq_comm

theorem isSC_perm {p q : Ω → Fin 6} (h : IsSC μ p q) : IsSC μ (π ∘ p) (π ∘ q) := by
  obtain ⟨B, hB, h | h⟩ := h
  · refine ⟨B.map π.toEmbedding, by simp [hB], Or.inl fun a b hab => ?_⟩
    rw [← π.apply_symm_apply a, ← π.apply_symm_apply b, table_perm] at hab
    have := h _ _ hab
    simp only [Finset.mem_map_equiv] at this ⊢
    simpa using this
  · refine ⟨B.map π.toEmbedding, by simp [hB], Or.inr fun a b hab => ?_⟩
    rw [← π.apply_symm_apply a, ← π.apply_symm_apply b, table_perm] at hab
    have := h _ _ hab
    simp only [Finset.mem_map_equiv] at this ⊢
    simpa using this

/-- Paper Lemma 4.5: "a pair `(p,q)` of `J` is sc if and only if `(π∘p, π∘q)` is". -/
theorem isSC_perm_iff {p q : Ω → Fin 6} : IsSC μ (π ∘ p) (π ∘ q) ↔ IsSC μ p q := by
  refine ⟨fun h => ?_, isSC_perm π⟩
  have := isSC_perm π⁻¹ h
  simpa [← Function.comp_assoc] using this

/-- Exchanging the two words does not change split-compatibility. -/
theorem isSC_comm {p q : Ω → Fin 6} (h : IsSC μ p q) : IsSC μ q p := by
  obtain ⟨B, hB, h | h⟩ := h
  · exact ⟨B, hB, Or.inl fun a b hab => (h b a (by rwa [table_comm])).symm⟩
  · exact ⟨B, hB, Or.inr fun a b hab => fun hh => h b a (by rwa [table_comm]) hh.symm⟩

/-- Paper Lemma 4.5: "`γ(u,v)` is a pair of record of `πJ` if `(u,v)` is a pair of record of
`J`", for `γ = (π, 0)`. -/
theorem isRecord_perm {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6} (h : IsRecord μ J u v) :
    IsRecord μ ((fun w => π ∘ w) '' J) (π ∘ u) (π ∘ v) := by
  obtain ⟨hu, hv, hsc, hmin⟩ := h
  refine ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, fun h' => hsc ((isSC_perm_iff π).mp h'), ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [isSC_perm_iff, agr_perm, agr_perm]
  exact hmin p hp q hq

/-- Paper Lemma 4.5, the exchange of `u` and `v` (`γ = (1, 1)`). -/
theorem isRecord_swap {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6} (h : IsRecord μ J u v) :
    IsRecord μ J v u := by
  obtain ⟨hu, hv, hsc, hmin⟩ := h
  exact ⟨hv, hu, fun h' => hsc (isSC_comm h'), fun p hp q hq => agr_comm u v ▸ hmin p hp q hq⟩

/-- Paper Lemma 4.5: "`πJ` consists of balanced words". -/
theorem balanced_perm {w : Ω → Fin 6} (h : IsBalancedWord μ w) : IsBalancedWord μ (π ∘ w) := by
  refine ⟨measurable_of_finite _ |>.comp h.1, fun a => ?_⟩
  have : (π ∘ w) ⁻¹' {a} = w ⁻¹' {π.symm a} := by ext x; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [this, h.2]

theorem balanced_image {J : Set (Ω → Fin 6)} (h : ∀ w ∈ J, IsBalancedWord μ w) :
    ∀ w ∈ (fun w => π ∘ w) '' J, IsBalancedWord μ w := by
  rintro _ ⟨w, hw, rfl⟩; exact balanced_perm π (h w hw)

/-- Paper Lemma 4.5: "`πJ` is rainbow-free if `J` is". -/
theorem rainbowFree_perm {J : Set (Ω → Fin 6)} (h : RainbowFree μ J) :
    RainbowFree μ ((fun w => π ∘ w) '' J) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨s, hs, rfl⟩ a b c d e f hnd ⟨h1, h2, h3⟩
  refine h p hp q hq s hs (π.symm a) (π.symm b) (π.symm c) (π.symm d) (π.symm e) (π.symm f) ?_
    ⟨?_, ?_, ?_⟩
  · have := hnd.map π.symm.injective
    simpa using this
  · rwa [← table_perm π, π.apply_symm_apply, π.apply_symm_apply]
  · rwa [← table_perm π, π.apply_symm_apply, π.apply_symm_apply]
  · rwa [← table_perm π, π.apply_symm_apply, π.apply_symm_apply]

/-- Paper Lemma 4.5: "`πJ` is `d`-covering if `J` is". -/
theorem covering_perm {J : Set (Ω → Fin 6)} {d : ℕ} (h : Covering μ d J) :
    Covering μ d ((fun w => π ∘ w) '' J) := by
  intro n hn P' hP' σ hσ a
  choose P hPJ hPe using hP'
  have hP : ∀ i x, P' i x = π (P i x) := fun i x => by rw [← hPe i]; rfl
  have hset : ∀ x, (∀ i, P' i x = σ i) ↔ (∀ i, P i x = π.symm (σ i)) := fun x => by
    simp only [hP, Equiv.apply_eq_iff_eq_symm_apply]
  have hσ' : 0 < μ.real {x | ∀ i, P i x = π.symm (σ i)} := by
    simpa only [hset] using hσ
  obtain ⟨w, hw, hpos⟩ := h n hn P hPJ (fun i => π.symm (σ i)) hσ' (π.symm a)
  refine ⟨π ∘ w, ⟨w, hw, rfl⟩, ?_⟩
  have : {x | (∀ i, P' i x = σ i) ∧ (π ∘ w) x = a}
      = {x | (∀ i, P i x = π.symm (σ i)) ∧ w x = π.symm a} := by
    ext x
    simp only [Set.mem_ofPred_eq, hset, Function.comp_apply, Equiv.apply_eq_iff_eq_symm_apply]
  rw [this]; exact hpos

end Sym

/-! ### Renaming of averaging functionals (paper Lemma 6.1, `lem:Gsym`) -/

/-- `t.rename 1 = t`. -/
theorem AvgTriple.rename_one (t : AvgTriple) : t.rename 1 = t := by
  cases t; rfl

/-- `(t.rename σ).rename ρ = t.rename (σ * ρ)` (`(σ * ρ) x = σ (ρ x)`). -/
theorem AvgTriple.rename_rename (t : AvgTriple) (σ ρ : Equiv.Perm (Fin 6)) :
    (t.rename σ).rename ρ = t.rename (σ * ρ) := by
  cases t; rfl

@[simp] theorem AvgTriple.rename_κ (t : AvgTriple) (ρ : Equiv.Perm (Fin 6)) :
    (t.rename ρ).κ = t.κ := rfl

/-- The average word is invariant under renaming: `g_AW ∘ ρ = g_AW` (paper §6.3: "the average-word
row is invariant under renaming the colours"). -/
theorem gAW_rename (ρ : Equiv.Perm (Fin 6)) (κ : ℚ) :
    (⟨2, g2 gAW, κ⟩ : AvgTriple).rename ρ = ⟨2, g2 gAW, κ⟩ := by
  simp only [AvgTriple.rename, AvgTriple.mk.injEq, heq_eq_eq, true_and, and_true]
  funext σ a
  simp [g2, gAW, ρ.injective.eq_iff]

/-- Paper Lemma 6.1: `G^{g∘ρ}_P(w) = G^g_{ρP}(ρ w)`. -/
theorem avgG_rename (t : AvgTriple) (ρ : Equiv.Perm (Fin 6)) (P : Fin t.k → Ω → Fin 6)
    (w : Ω → Fin 6) :
    avgG μ (t.rename ρ).g P w = avgG μ t.g (fun i => ρ ∘ P i) (ρ ∘ w) := by
  unfold avgG AvgTriple.rename
  symm
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin t.k)) ρ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext x
  simp [Equiv.arrowCongr_apply]

/-- Paper Lemma 6.1: `Ḡ^{g∘ρ}_P = Ḡ^g_{ρP}`. -/
theorem avgGBar_rename (t : AvgTriple) (ρ : Equiv.Perm (Fin 6)) (P : Fin t.k → Ω → Fin 6) :
    avgGBar μ (t.rename ρ).g P = avgGBar μ t.g (fun i => ρ ∘ P i) := by
  unfold avgGBar AvgTriple.rename typeMass gBar
  symm
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin t.k)) ρ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  · congr 1
    ext x
    simp [Equiv.arrowCongr_apply]
  · congr 2
    exact (Equiv.sum_comp ρ (fun a => t.g (fun i => ρ (σ i)) a)).symm

/-- If `J` is averaging for `t.rename ρ`, then `ρ J` is averaging for `t` (the step of the proof
of paper Theorem 6.2 that uses `(2, g∘ρ, κ) ∈ 𝒢*`). -/
theorem averaging_image (t : AvgTriple) (ρ : Equiv.Perm (Fin 6)) {J : Set (Ω → Fin 6)}
    (h : Averaging μ {t.rename ρ} J) : Averaging μ {t} ((fun w => ρ ∘ w) '' J) := by
  intro t' ht' P' hP'
  rw [Set.mem_singleton_iff] at ht'
  subst ht'
  choose P hPJ hPe using hP'
  obtain ⟨w, hw, hle⟩ := h (t'.rename ρ) rfl P hPJ
  refine ⟨ρ ∘ w, ⟨w, hw, rfl⟩, ?_⟩
  have hP : P' = fun i => ρ ∘ P i := funext fun i => (hPe i).symm
  rw [avgG_rename, avgGBar_rename] at hle
  rw [hP]
  exact hle

/-- A set of triples closed under renaming of the colours. -/
def RenameStable (𝒢 : Set AvgTriple) : Prop := ∀ t ∈ 𝒢, ∀ ρ : Equiv.Perm (Fin 6), t.rename ρ ∈ 𝒢

/-- For a set `𝒢` closed under renaming, `πJ` is `𝒢`-averaging if `J` is. -/
theorem averaging_perm {𝒢 : Set AvgTriple} (h𝒢 : RenameStable 𝒢) (π : Equiv.Perm (Fin 6))
    {J : Set (Ω → Fin 6)} (h : Averaging μ 𝒢 J) : Averaging μ 𝒢 ((fun w => π ∘ w) '' J) := by
  intro t ht
  exact averaging_image t π (h.mono (Set.singleton_subset_iff.mpr (h𝒢 t ht π))) t rfl

/-! ### The set `𝒢*` of paper Theorem 6.2 -/

/-- Paper Theorem 6.2: "`𝒢*` is the finite set of the triples `(2, g∘ρ, κ)` for the averaging
certificates among the `𝓡_i`, with their functionals `g` and constants `κ`, and all `ρ ∈ S₆`."
Here `base` is the list of the triples `(2, g, κ)` of the certificates. -/
def Gstar (base : List AvgTriple) : Set AvgTriple :=
  {t | ∃ b ∈ base, ∃ ρ : Equiv.Perm (Fin 6), t = b.rename ρ}

theorem Gstar_finite (base : List AvgTriple) : (Gstar base).Finite := by
  have : Gstar base = ⋃ b ∈ base, Set.range (fun ρ : Equiv.Perm (Fin 6) => b.rename ρ) := by
    ext t; simp [Gstar, eq_comm]
  rw [this]
  exact Set.Finite.biUnion base.finite_toSet fun b _ => Set.finite_range _

theorem Gstar_pos (base : List AvgTriple) (h : ∀ b ∈ base, 0 < b.κ) :
    ∀ t ∈ Gstar base, 0 < t.κ := by
  rintro t ⟨b, hb, ρ, rfl⟩
  exact h b hb

theorem Gstar_stable (base : List AvgTriple) : RenameStable (Gstar base) := by
  rintro t ⟨b, hb, σ, rfl⟩ ρ
  exact ⟨b, hb, σ * ρ, AvgTriple.rename_rename b σ ρ⟩

theorem mem_Gstar {base : List AvgTriple} {b : AvgTriple} (hb : b ∈ base) : b ∈ Gstar base :=
  ⟨b, hb, 1, (AvgTriple.rename_one b).symm⟩

end Erdos811
