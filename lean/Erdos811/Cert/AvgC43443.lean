/-
An averaging certificate with a general averaging functional (paper §6.3, the scheme S(θ): "where
no such certificate was found on the low region: six instances with an averaging row for one
functional g found by linear programming").

Files: `prover/lanes/LQT/certs_sf/c43443_free_t1los_AVG_c<a>.json`, `a = 0, …, 5` (class 43443,
region `t ≤ 1.02 λ`).  The mixed row of the files is
`-6 ∑_τ g(τ) μ(τ) + ∑_{s∈S} (∑_a g(s,a)) D(s) + 57 ∑_b D(0,b) ≥ 0` (paper §5.3), i.e. the averaging
row for `(g, κ)` with `κ = 57/6`; `g` is the table `g43443` below (integers between -20 and 20,
zero on the types whose cell is outside the support).

Statement: a rainbow-free, 2-covering family of balanced words that is averaging for a set of
triples containing `(2, g, 57/6)` has no pair of record whose table has the support of class 43443
and satisfies `t = ∑_a D(a,a) ≤ 1.02 λ`.  (The region `t ≥ 1.02 λ` of this class is treated by six
average-word instances, files `c43443_t1hi_AW_*`; not included here.)
-/
import Erdos811.Engine.Avg

open MeasureTheory Erdos811.Engine

namespace Erdos811.Cert

/-- The support of class 43443 (15 cells). -/
def c43443Support : List (Fin 6 × Fin 6) :=
  [(0, 0), (0, 3), (0, 5), (1, 1), (1, 2), (1, 3), (2, 2), (2, 4), (3, 0), (3, 1), (3, 3), (4, 1), (4, 4), (5, 0), (5, 5)]

/-- The functional of the files: `g43443 a b c` is entry `36 a + 6 b + c` of the table. -/
def g43443 (a b c : Fin 6) : Int :=
  ([20, 20, 20, 20, -20, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 20, 20, 20, 20, 19, 0, 0, 0, 0, 0, 0, 9, 20, 20, 20, 20, 20,
   0, 0, 0, 0, 0, 0, 20, 20, -20, -20, -4, -20, 9, 20, 20, 9, 20, 9, -9, 20, -20, 20, -20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 20, 20, -20, -20, -20, 0, 0, 0, 0, 0, 0, 20, 20, 20, 20, 20, 20, 0, 0, 0, 0, 0, 0,
   -5, 6, 7, 7, 20, 6, 5, 20, -20, 20, 17, -20, 0, 0, 0, 0, 0, 0, 8, -20, -20, 20, -20, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 8, 20, 20, 20, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20, 2, -20, -20, 20, -20, 0, 0, 0, 0, 0, 0,
   -5, 6, 6, 6, 20, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, -20, -20, 20, -20, 20] : List Int).getD (36 * a.val + 6 * b.val + c.val) 0

/-- The hypothesis of the files: `-50 ∑_a D(a,a) ≥ -51 λ`, i.e. `t ≤ 1.02 λ`. -/
def c43443Hyps : List TableHyp :=
  [([((0, 0), -50), ((1, 1), -50), ((2, 2), -50), ((3, 3), -50), ((4, 4), -50), ((5, 5), -50)], -51)]

def c43443_jsons (a : Fin 6) : String :=
  [include_str "../../../prover/lanes/LQT/certs_sf/c43443_free_t1los_AVG_c0.json",
   include_str "../../../prover/lanes/LQT/certs_sf/c43443_free_t1los_AVG_c1.json",
   include_str "../../../prover/lanes/LQT/certs_sf/c43443_free_t1los_AVG_c2.json",
   include_str "../../../prover/lanes/LQT/certs_sf/c43443_free_t1los_AVG_c3.json",
   include_str "../../../prover/lanes/LQT/certs_sf/c43443_free_t1los_AVG_c4.json",
   include_str "../../../prover/lanes/LQT/certs_sf/c43443_free_t1los_AVG_c5.json"].getD a.val ""

def c43443_lrats (a : Fin 6) : String :=
  [include_str "../../.lake/m2/c43443_free_t1los_AVG_c0.lrat",
   include_str "../../.lake/m2/c43443_free_t1los_AVG_c1.lrat",
   include_str "../../.lake/m2/c43443_free_t1los_AVG_c2.lrat",
   include_str "../../.lake/m2/c43443_free_t1los_AVG_c3.lrat",
   include_str "../../.lake/m2/c43443_free_t1los_AVG_c4.lrat",
   include_str "../../.lake/m2/c43443_free_t1los_AVG_c5.lrat"].getD a.val ""

/-- The checker accepts the six instances: support `c43443Support`, hypotheses `c43443Hyps`,
`σ* = (0,0)`, the functional `g43443`, `κ = 57/6`, coverage depth 2.  Scale `c = 6`; the
multipliers of the row sums are `R = (342, 0, 0, 0, 0, 0)` (`57 ∑_b D(0,b) = 57 λ`), `C = 0`. -/
theorem c43443_check : (List.finRange 6).all (fun a =>
    checkCertAvg (c43443_jsons a) (c43443_lrats a) c43443Support c43443Hyps (0, 0) a g43443 57 6 6
      [342, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0] 2) = true := by
  native_decide

/-- **Class 43443, low region, averaging functional.**  Let `J` be a rainbow-free, 2-covering
family of balanced words on a probability space which is `𝒢`-averaging for a set `𝒢` of triples
that contains `(2, g43443, 57/6)`.  Then no pair of record `(u, v)` of `J` has a table `D` with
support `c43443Support` and `50 ∑_a D(a,a) ≤ 51 λ`. -/
theorem no_record_c43443_low {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w)
    (hrf : RainbowFree μ J) (hcov : Covering μ 2 J) (𝒢 : Set AvgTriple) (havg : Averaging μ 𝒢 J)
    (h𝒢 : (⟨2, g2 g43443, 57 / 6⟩ : AvgTriple) ∈ 𝒢) (u v : Ω → Fin 6) (hrec : IsRecord μ J u v)
    (hS : ∀ a b : Fin 6, 0 < table μ u v a b ↔ (a, b) ∈ c43443Support)
    (ht : 50 * ∑ a : Fin 6, table μ u v a a ≤ 51 / 6) : False := by
  have hall : ∀ a : Fin 6, checkCertAvg (c43443_jsons a) (c43443_lrats a) c43443Support
      c43443Hyps (0, 0) a g43443 57 6 6 [342, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0] 2 = true :=
    fun a => List.all_eq_true.mp c43443_check a (List.mem_finRange a)
  refine no_record_of_checkCertAvg hall μ J hbal hrf hcov 𝒢 havg ?_ u v hrec hS
    (fun t ht' => by
      simp only [c43443Hyps, List.mem_singleton] at ht'
      subst ht'
      simp only [Fin.sum_univ_six] at ht
      simp [TableHyp.Holds]
      linarith)
  have : ((57 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) = 57 / 6 := by norm_num
  rw [this]
  exact h𝒢

end Erdos811.Cert
