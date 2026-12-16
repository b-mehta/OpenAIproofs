module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Real structures and alternating pairings for relative periods

* Vectors, matrices and spaces over ℂ, standard real structure.
* Conjugation `star` on vectors, `barM` on matrices; `vx`, `vy` real and imaginary
  parts of vectors (still complex).
* `Pairing`: real skew-symmetric matrix ω.
* `ω.area p`: area Ω(Re p, Im p).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix
open Complex (I)
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {ι κ σ : Type*}

/-- Entrywise conjugation. -/
def barM (A : Matrix ι κ ℂ) : Matrix ι κ ℂ := A.map conj

/-- Real part as complex vector. -/
def vx : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).re
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

/-- Imaginary part as complex vector. -/
def vy : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).im
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

/-- Alternating pairing over the reals (complexified). -/
@[ext] structure Pairing (ι : Type*) where
  mat : Matrix ι ι ℂ
  skew : matᵀ = -mat
  real : barM mat = mat

namespace Pairing

variable [Fintype ι] (ω : Pairing ι) {x y : ι → ℂ}

def bilin : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x ⬝ᵥ (ω.mat *ᵥ y))
    (by simp [add_dotProduct]) (by simp [smul_dotProduct])
    (by simp [dotProduct_add, mulVec_add]) (by simp [dotProduct_smul, mulVec_smul])

def rad : Submodule ℂ (ι → ℂ) := LinearMap.ker ω.mat.mulVecLin

def area (p : ι → ℂ) : ℝ := (ω.bilin (vx p) (vy p)).re

end Pairing
end OAI.NumberTheory.Transcendence.Arcs
