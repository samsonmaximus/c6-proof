/-
Basic objects of the class (b) completeness statement (lane L-LEAN-Q2; merged from `lean_q/ErdosQ/Basic.lean`,
namespace `ErdosQ` renamed to `Erdos811.Census`).

* cells `Fin 6 × Fin 6`, cell `(a, b)` has bit index `6a + b` (as in the audit and `gen_phi.py`);
* the group `Γ = Equiv.Perm (Fin 6) × Bool` of order 1440, acting on cells by
  `(π, false) (a, b) = (π a, π b)` and `(π, true) (a, b) = (π b, π a)`, and on supports by images;
* the 20 split-compatible masks of `Erdos811/Masks.lean`;
* class (b), cube records and `Matches`.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Image
import Erdos811.Masks

namespace Erdos811.Census

/-- A cell `(a, b)` of the 6 × 6 table. -/
abbrev Cell := Fin 6 × Fin 6

/-- The bit index `6a + b` of the cell `(a, b)`. -/
def idx (s : Cell) : Nat := 6 * s.1.val + s.2.val

/-- The cell with bit index `n` (for `n < 36`). -/
def cellOf (n : Nat) : Cell := (⟨n / 6 % 6, Nat.mod_lt _ (by decide)⟩, ⟨n % 6, Nat.mod_lt _ (by decide)⟩)

theorem idx_lt (s : Cell) : idx s < 36 := by
  have := s.1.isLt; have := s.2.isLt; unfold idx; omega

@[simp] theorem cellOf_idx (s : Cell) : cellOf (idx s) = s := by
  have := s.1.isLt; have := s.2.isLt
  ext <;> simp only [cellOf, idx] <;> omega

theorem idx_cellOf {n : Nat} (h : n < 36) : idx (cellOf n) = n := by
  simp only [cellOf, idx]; omega

theorem idx_inj {s t : Cell} (h : idx s = idx t) : s = t := by
  rw [← cellOf_idx s, h, cellOf_idx]

/-! ### The group Γ -/

/-- `Γ`: a colour permutation, optionally composed with the transposition of the table. -/
abbrev Gam := Equiv.Perm (Fin 6) × Bool

/-- The action of `Γ` on cells. -/
def act (g : Gam) (s : Cell) : Cell := if g.2 then (g.1 s.2, g.1 s.1) else (g.1 s.1, g.1 s.2)

/-- The product in `Γ`: `act (gmul g h) = act g ∘ act h`. -/
def gmul (g h : Gam) : Gam := (g.1 * h.1, xor g.2 h.2)

/-- The inverse in `Γ`. -/
def ginv (g : Gam) : Gam := (g.1⁻¹, g.2)

theorem act_gmul (g h : Gam) (s : Cell) : act (gmul g h) s = act g (act h s) := by
  obtain ⟨π, b⟩ := g; obtain ⟨ρ, c⟩ := h
  cases b <;> cases c <;> simp [act, gmul]

@[simp] theorem act_ginv_act (g : Gam) (s : Cell) : act (ginv g) (act g s) = s := by
  obtain ⟨π, b⟩ := g; cases b <;> simp [act, ginv]

@[simp] theorem act_act_ginv (g : Gam) (s : Cell) : act g (act (ginv g) s) = s := by
  obtain ⟨π, b⟩ := g; cases b <;> simp [act, ginv]

@[simp] theorem ginv_ginv (g : Gam) : ginv (ginv g) = g := by
  simp [ginv]

/-- The image of a support under `g`. -/
def gimg (g : Gam) (S : Finset Cell) : Finset Cell := S.image (act g)

theorem mem_gimg {g : Gam} {S : Finset Cell} {s : Cell} : s ∈ gimg g S ↔ act (ginv g) s ∈ S := by
  unfold gimg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; simpa using ht
  · intro h; exact ⟨_, h, by simp⟩

theorem gimg_gmul (g h : Gam) (S : Finset Cell) : gimg (gmul g h) S = gimg g (gimg h S) := by
  simp only [gimg, Finset.image_image]
  congr 1; funext s; exact act_gmul g h s

/-! ### The 20 masks of split-compatibility

`maskSets`, `inB` and `inMask` are those of `Erdos811/Masks.lean` (lane L-LEAN-Q2 had verbatim
copies of them in `lean_q/ErdosQ/Basic.lean`; the copies are deleted in the merge). -/

/-- The `k`-th split-compatible mask as a set of cells. -/
def scMask (k : Fin 20) : Finset Cell := Finset.univ.filter fun s => inMask k s.1 s.2 = true

/-! ### Class (b) -/

/-- Total support: every cell of `S` lies on a permutation contained in `S`. -/
def TotalSupport (S : Finset Cell) : Prop :=
  ∀ s ∈ S, ∃ σ : Equiv.Perm (Fin 6), σ s.1 = s.2 ∧ ∀ i, (i, σ i) ∈ S

/-- Class (b): the full diagonal, total support, and contained in none of the 20 masks. -/
def ClassB (S : Finset Cell) : Prop :=
  (∀ a : Fin 6, (a, a) ∈ S) ∧ TotalSupport S ∧ ∀ k : Fin 20, ¬ S ⊆ scMask k

/-! ### Cubes and singles -/

/-- The set of cells whose bits are set in the mask `m` (bit `6a + b` for cell `(a, b)`). -/
def maskSet (m : Nat) : Finset Cell := Finset.univ.filter fun s => m.testBit (idx s) = true

theorem mem_maskSet {m : Nat} {s : Cell} : s ∈ maskSet m ↔ m.testBit (idx s) = true := by
  simp [maskSet]

/-- A cube record of the audit's `cube_table.json`: the record number `gid`, and the masks of the
cells forced in (`pos`) and forced out (`neg`). -/
structure CubeRec where
  gid : Nat
  pos : Nat
  neg : Nat
deriving Inhabited, Repr

/-- `S` lies in the cube `c`: it contains the cells of `pos` and none of the cells of `neg`. -/
def Matches (S : Finset Cell) (c : CubeRec) : Prop :=
  maskSet c.pos ⊆ S ∧ Disjoint (maskSet c.neg) S

end Erdos811.Census
