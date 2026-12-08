/-
The intended assignment of a support `T` and what each clause family of `genClauses` says about it
(lane L-LEAN-Q2):

* for `T` of class (b) with `key T ≤ key (g • T)` for every `g ∈ Γ`, the clauses of `diagCl`,
  `permCl`, `totCl`, `nscCl` and `lexCl` all have a true literal under `asg T`;
* a cube clause `cubeClause c g` is false under `asg T` iff `T` matches the image `g • c`, i.e.
  `ginv g • T` matches `c` (only the direction used is proved);
* a single clause `singleClause R` is false under `asg T` iff `T = maskSet R`.

The symmetry part: `key T` is the number with bit `6a+b` set for each cell `(a,b) ∈ T`; every orbit
has an element of minimal key (`exists_lexLeader`); the LEX clauses of `g` are satisfied by
"prefix of length `j` equal" because a first difference `T` 1, `g • T` 0 at bit `35 - j` would
give `key (g • T) < key T` (`Nat.lt_of_testBit`).
-/
import Erdos811.Lrat
import Erdos811.Census.Gen
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find

namespace Erdos811.Census

/-! ### Literals -/

theorem litTrue_pl (a : Nat → Bool) (v : Nat) : litTrue a (pl v) = a v := by
  have h : ((v : Int) + 1).natAbs = v + 1 := by omega
  simp [litTrue, pl, h]

theorem litTrue_nl (a : Nat → Bool) (v : Nat) : litTrue a (nl v) = !a v := by
  have h : (-((v : Int) + 1)).natAbs = v + 1 := by omega
  have h2 : ¬ (0 < -((v : Int) + 1)) := by omega
  simp only [litTrue, nl, h, Nat.add_sub_cancel, h2, decide_false]
  cases a v <;> rfl

/-- All literals of `c` are false under `a`. -/
def Falsified (a : Nat → Bool) (c : List Int) : Prop := ∀ i ∈ c, litTrue a i = false

theorem Falsified.pl {a : Nat → Bool} {c : List Int} (h : Falsified a c) {v : Nat}
    (hv : Erdos811.Census.pl v ∈ c) : a v = false := by
  have := h _ hv; rwa [litTrue_pl] at this

theorem Falsified.nl {a : Nat → Bool} {c : List Int} (h : Falsified a c) {v : Nat}
    (hv : Erdos811.Census.nl v ∈ c) : a v = true := by
  have := h _ hv; rw [litTrue_nl] at this; simpa using this

/-! ### The intended assignment -/

/-- The permutation `σ` lies inside `T`. -/
def permIn (T : Finset Cell) (σ : Equiv.Perm (Fin 6)) : Bool := decide (∀ i, (i, σ i) ∈ T)

/-- `T` and `g • T` agree on the first `j` compared bits (bits `35, …, 36 - j`). -/
def peq (T : Finset Cell) (g : Gam) (j : Nat) : Bool :=
  decide (∀ i, i < j → (posCell i ∈ T ↔ act (ginv g) (posCell i) ∈ T))

/-- The intended assignment of the support `T`. -/
def asg (T : Finset Cell) (n : Nat) : Bool :=
  if n < 36 then decide (cellOf n ∈ T)
  else if n < 36 + nP then permIn T (permAt (n - 36))
  else peq T (gamAt ((n - 36 - nP) / 37)) ((n - 36 - nP) % 37)

theorem asg_cell (T : Finset Cell) {n : Nat} (h : n < 36) : asg T n = decide (cellOf n ∈ T) := by
  simp [asg, h]

theorem asg_idx (T : Finset Cell) (s : Cell) : asg T (idx s) = decide (s ∈ T) := by
  rw [asg_cell T (idx_lt s), cellOf_idx]

theorem asg_pVar (T : Finset Cell) {j : Nat} (h : j < nP) : asg T (pVar j) = permIn T (permAt j) := by
  have h1 : ¬ (36 + j < 36) := by omega
  have h2 : 36 + j < 36 + nP := by omega
  simp [asg, pVar, h1, h2]

theorem asg_eVar (T : Finset Cell) (k : Nat) {j : Nat} (h : j < 37) :
    asg T (eVar k j) = peq T (gamAt k) j := by
  have h1 : ¬ (36 + nP + 37 * k + j < 36) := by omega
  have h2 : ¬ (36 + nP + 37 * k + j < 36 + nP) := by omega
  have h3 : (36 + nP + 37 * k + j - 36 - nP) / 37 = k := by omega
  have h4 : (36 + nP + 37 * k + j - 36 - nP) % 37 = j := by omega
  simp only [asg, eVar, h1, h2, ↓reduceIte, h3, h4]

/-! ### Scope clauses -/

theorem diagCl_sat {T : Finset Cell} (hT : ClassB T) {c : List Int} (hc : c ∈ diagCl)
    (hf : Falsified (asg T) c) : False := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
  have := hf.pl (List.mem_singleton_self _)
  rw [asg_idx] at this
  simp [hT.1 a] at this

theorem permAt_of_mem (σ : Equiv.Perm (Fin 6)) : ∃ j, j < nP ∧ permAt j = σ := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 (mem_allPerms σ)
  refine ⟨j, hj, ?_⟩
  simp [permAt, allPermsArr, hj, he]

theorem permCl_sat {T : Finset Cell} {c : List Int} (hc : c ∈ permCl)
    (hf : Falsified (asg T) c) : False := by
  simp only [permCl, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, r, -, rfl⟩ := hc
  have h1 := hf.nl (v := pVar j) (by simp)
  have h2 := hf.pl (v := idx (r, permAt j r)) (by simp)
  rw [asg_pVar T hj] at h1
  rw [asg_idx] at h2
  simp only [permIn, decide_eq_true_eq] at h1
  simp [h1 r] at h2

theorem totCl_sat {T : Finset Cell} (hT : ClassB T) {c : List Int} (hc : c ∈ totCl)
    (hf : Falsified (asg T) c) : False := by
  simp only [totCl, List.mem_map] at hc
  obtain ⟨s, -, rfl⟩ := hc
  have h1 := hf.nl (List.mem_cons_self ..)
  rw [asg_idx] at h1
  obtain ⟨σ, hσ1, hσ2⟩ := hT.2.1 s (by simpa using h1)
  obtain ⟨j, hj, rfl⟩ := permAt_of_mem σ
  have h2 := hf.pl (v := pVar j) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, by simp [hj, hσ1], rfl⟩))
  rw [asg_pVar T hj] at h2
  simp only [permIn, decide_eq_false_iff_not] at h2
  exact h2 hσ2

theorem nscCl_sat {T : Finset Cell} (hT : ClassB T) {c : List Int} (hc : c ∈ nscCl)
    (hf : Falsified (asg T) c) : False := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨s, hs, hsk⟩ := Finset.not_subset.1 (hT.2.2 k)
  have hin : inMask k s.1 s.2 = false := by simpa [scMask] using hsk
  have := hf.pl (v := idx s) (List.mem_map.2 ⟨s, by simp [mem_allCells, hin], rfl⟩)
  rw [asg_idx] at this
  simp [hs] at this

/-! ### Symmetry breaking -/

/-- The key of a support: bit `6a + b` is set iff `(a, b) ∈ T`.  The audit's canonical member of an
orbit is the one of least key. -/
def key (T : Finset Cell) : Nat :=
  ((List.range 36).filter fun t => decide (cellOf t ∈ T)).foldr (fun t acc => 2 ^ t ||| acc) 0

theorem testBit_foldr_or (l : List Nat) (i : Nat) :
    (l.foldr (fun t acc => 2 ^ t ||| acc) 0).testBit i = decide (i ∈ l) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, ih, List.mem_cons]
    by_cases h : t = i
    · subst h; simp
    · simp [h, Ne.symm h]

theorem testBit_key (T : Finset Cell) (i : Nat) :
    (key T).testBit i = decide (i < 36 ∧ cellOf i ∈ T) := by
  simp [key, testBit_foldr_or, List.mem_filter, List.mem_range]

/-- A first difference, `T` 1 and `g • T` 0, makes `g • T` smaller. -/
theorem key_lt_of_first_diff {T : Finset Cell} {g : Gam} {j : Nat} (hj : j < 36)
    (hpre : ∀ i, i < j → (posCell i ∈ T ↔ act (ginv g) (posCell i) ∈ T))
    (hx : posCell j ∈ T) (hy : act (ginv g) (posCell j) ∉ T) : key (gimg g T) < key T := by
  refine Nat.lt_of_testBit (35 - j) ?_ ?_ ?_
  · rw [testBit_key]; simp only [mem_gimg, decide_eq_false_iff_not, not_and]
    intro _; exact hy
  · rw [testBit_key]; simp only [decide_eq_true_eq]; exact ⟨by omega, hx⟩
  · intro t ht
    rw [testBit_key, testBit_key]
    by_cases h36 : t < 36
    · have e : posCell (35 - t) = cellOf t := by simp only [posCell]; congr 1; omega
      have := hpre (35 - t) (by omega)
      rw [e] at this
      simp [h36, mem_gimg, this]
    · simp [h36]

/-- Every orbit has a member of least key. -/
theorem exists_lexLeader (S : Finset Cell) : ∃ g0 : Gam, ∀ g : Gam, key (gimg g0 S) ≤ key (gimg g S) := by
  classical
  have hP : ∃ n, ∃ g : Gam, key (gimg g S) = n := ⟨_, (1, false), rfl⟩
  obtain ⟨g0, hg0⟩ := Nat.find_spec hP
  exact ⟨g0, fun g => hg0 ▸ Nat.find_min' hP ⟨g, rfl⟩⟩

theorem lexLeader_min {S : Finset Cell} {g0 : Gam} (h : ∀ g : Gam, key (gimg g0 S) ≤ key (gimg g S))
    (g : Gam) : key (gimg g0 S) ≤ key (gimg g (gimg g0 S)) := by
  rw [← gimg_gmul]; exact h _

theorem peq_zero (T : Finset Cell) (g : Gam) : peq T g 0 = true := by
  simp only [peq]; exact decide_eq_true fun i hi => absurd hi (Nat.not_lt_zero _)

theorem peq_succ {T : Finset Cell} {g : Gam} {j : Nat} (h : peq T g j = true)
    (hj : posCell j ∈ T ↔ act (ginv g) (posCell j) ∈ T) : peq T g (j + 1) = true := by
  simp only [peq, decide_eq_true_eq] at h ⊢
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact h i hi
  · exact hj

theorem lexStep_sat {T : Finset Cell} (hmin : ∀ g : Gam, key T ≤ key (gimg g T)) {k j : Nat}
    (hj : j < 36) {c : List Int} (hc : c ∈ lexStep k (gamAt k) j) (hf : Falsified (asg T) c) :
    False := by
  have hx : asg T (35 - j) = decide (posCell j ∈ T) := asg_cell T (by omega)
  have hy : asg T (idx (act (ginv (gamAt k)) (posCell j))) =
      decide (act (ginv (gamAt k)) (posCell j) ∈ T) := asg_idx T _
  have he0 := asg_eVar T k (j := j) (by omega)
  have he1 := asg_eVar T k (j := j + 1) (by omega)
  simp only [lexStep] at hc
  split_ifs at hc with hfix
  · -- a fixed position
    simp only [List.mem_singleton] at hc; subst hc
    have h1 := hf.nl (v := eVar k j) (by simp); have h2 := hf.pl (v := eVar k (j + 1)) (by simp)
    rw [he0] at h1; rw [he1] at h2
    have hcell : act (ginv (gamAt k)) (posCell j) = posCell j :=
      idx_inj (by rw [hfix, posCell, idx_cellOf (by omega)])
    rw [peq_succ h1 (by rw [hcell])] at h2
    exact Bool.noConfusion h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · have h1 := hf.nl (v := eVar k j) (by simp); have h2 := hf.nl (v := 35 - j) (by simp)
      have h3 := hf.pl (v := idx (act (ginv (gamAt k)) (posCell j))) (by simp)
      rw [he0] at h1; rw [hx] at h2; rw [hy] at h3
      simp only [peq, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3
      exact absurd (hmin (gamAt k)) (not_le.2 (key_lt_of_first_diff hj h1 h2 h3))
    · have h1 := hf.nl (v := eVar k j) (by simp); have h2 := hf.nl (v := 35 - j) (by simp)
      have h3 := hf.nl (v := idx (act (ginv (gamAt k)) (posCell j))) (by simp)
      have h4 := hf.pl (v := eVar k (j + 1)) (by simp)
      rw [he0] at h1; rw [hx] at h2; rw [hy] at h3; rw [he1] at h4
      simp only [decide_eq_true_eq] at h2 h3
      rw [peq_succ h1 (iff_of_true h2 h3)] at h4
      exact Bool.noConfusion h4
    · have h1 := hf.nl (v := eVar k j) (by simp); have h2 := hf.pl (v := 35 - j) (by simp)
      have h3 := hf.pl (v := idx (act (ginv (gamAt k)) (posCell j))) (by simp)
      have h4 := hf.pl (v := eVar k (j + 1)) (by simp)
      rw [he0] at h1; rw [hx] at h2; rw [hy] at h3; rw [he1] at h4
      simp only [decide_eq_false_iff_not] at h2 h3
      rw [peq_succ h1 (iff_of_false h2 h3)] at h4
      exact Bool.noConfusion h4

theorem lexCl_sat {T : Finset Cell} (hmin : ∀ g : Gam, key T ≤ key (gimg g T)) {c : List Int}
    (hc : c ∈ lexCl) (hf : Falsified (asg T) c) : False := by
  simp only [lexCl, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨k, -, hc⟩ := hc
  simp only [lexFor, List.mem_cons, List.mem_flatMap, List.mem_range] at hc
  rcases hc with rfl | ⟨j, hj, hc⟩
  · have := hf.pl (List.mem_singleton_self _)
    rw [asg_eVar T k (by omega), peq_zero] at this
    exact Bool.noConfusion this
  · exact lexStep_sat hmin hj hc hf

/-! ### Cube and single clauses -/

theorem matches_of_cubeClause {T : Finset Cell} {c : CubeRec} {g : Gam}
    (hf : Falsified (asg T) (cubeClause c g)) : Matches (gimg (ginv g) T) c := by
  constructor
  · intro p hp
    rw [mem_maskSet] at hp
    have := hf.nl (v := idx (act g p))
      (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨mem_allCells p, hp⟩, rfl⟩))
    rw [asg_idx] at this
    rw [mem_gimg, ginv_ginv]; simpa using this
  · rw [Finset.disjoint_left]
    intro n hn hnT
    rw [mem_maskSet] at hn
    have := hf.pl (v := idx (act g n))
      (List.mem_append_right _ (List.mem_map.2 ⟨n, List.mem_filter.2 ⟨mem_allCells n, hn⟩, rfl⟩))
    rw [asg_idx] at this
    rw [mem_gimg, ginv_ginv] at hnT
    simp [hnT] at this

theorem mem_of_imgCube {r : ImgRec} {c : CubeRec} (h : imgCube r = some c) : c ∈ certifiedCubes := by
  unfold imgCube at h
  split at h
  · rename_i c' hc'
    split_ifs at h
    cases h
    simp only [certifiedCubesArr, List.getElem?_toArray] at hc'
    exact List.mem_of_getElem? hc'
  · cases h

theorem cubeCl_matches {T : Finset Cell} {c : List Int} (hc : c ∈ cubeCl)
    (hf : Falsified (asg T) c) : ∃ g : Gam, ∃ cr ∈ certifiedCubes, Matches (gimg g T) cr := by
  simp only [cubeCl, List.mem_filterMap, Option.map_eq_some_iff] at hc
  obtain ⟨r, -, cr, hcr, rfl⟩ := hc
  exact ⟨ginv r.g, cr, mem_of_imgCube hcr, matches_of_cubeClause hf⟩

theorem eq_of_singleClause {T : Finset Cell} {R : Nat} (hf : Falsified (asg T) (singleClause R)) :
    T = maskSet R := by
  ext s
  rw [mem_maskSet]
  have hm : (if R.testBit (idx s) then nl (idx s) else pl (idx s)) ∈ singleClause R :=
    List.mem_map.2 ⟨s, mem_allCells s, rfl⟩
  by_cases h : R.testBit (idx s) = true
  · simp only [h, ↓reduceIte] at hm
    have := hf.nl hm; rw [asg_idx] at this; simpa [h] using this
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hm
    have := hf.pl hm; rw [asg_idx] at this; simpa [h] using this

end Erdos811.Census
