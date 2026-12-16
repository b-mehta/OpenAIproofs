module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Character Fourier transform as a Coord
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype

variable (G : Type*) [Fintype G] [AddCommGroup G]

def dft : Coord (AddChar G ℂ) G ℂ where
  mat := .of fun ξ x => ξ x
  inv := .of fun x ξ => ξ (-x) / card G
  mat_inv := by
    intro
    ext ξ η
    simp only [Matrix.mul_apply, of_apply, Matrix.one_apply, ← mul_div_assoc, ← Finset.sum_div,
      ← AddChar.sub_apply]
    rw [AddChar.sum_eq_ite]
    simp [sub_eq_zero, ite_div, card_ne_zero]
  inv_mat := by
    intro
    ext x y
    simp only [Matrix.mul_apply, of_apply, Matrix.one_apply, div_mul_eq_mul_div, ← Finset.sum_div,
      ← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp [neg_add_eq_zero, ite_div, card_ne_zero]

theorem dft_mat_apply (ξ x) : (dft G).mat ξ x = ξ x := rfl

theorem dft_inv_apply (x : G) (ξ : AddChar G ℂ) :
    (dft G).inv x ξ = ξ (-x) / card G := rfl

theorem dft_small : (dft G).Small 0 :=
  ⟨fun ξ x => by simp [dft_mat_apply],
   fun x ξ => by
      rw [dft_inv_apply, norm_div, AddChar.norm_apply, Complex.norm_natCast, Real.exp_zero]
      exact one_div_le_one_div_of_le zero_lt_one
        (by exact_mod_cast (card_pos (α := G))) |>.trans (by simp)⟩

variable {G}

variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq (AddChar G ℂ)]

/-- With an idle register carrying weights. -/
theorem dft_change_idle_weight [DecidableEq G] (u : G) (w : I → ℂ) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F
        (basisMap ℂ (fun x : G × I => (x.1 + u, x.2)) * diagonal (fun x => w x.2)) =
      diagonal (fun x => x.1 u * w x.2) := by
  dsimp only
  rw [Coord.change_eq_iff_comm, ← Matrix.mul_assoc, mul_basisMap]
  ext ⟨ξ,i⟩ ⟨x,j⟩
  simp [dft_mat_apply, AddChar.map_add_eq_mul, Matrix.one_apply]
  split_ifs with h
  · subst j; ring
  · ring

end OAI.NumberTheory.Transcendence.MatrixApprox
