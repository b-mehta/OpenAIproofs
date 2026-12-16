module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Coordinates over an extension

Additions to linear algebra for passing from vector spaces to matrix systems.

* `LinearMap.toMatrixOver σ b c f`: matrix, entries via σ.
* `LinearEquiv.toGL b c e`: as a unit.
* `LinearMap.baseChange₂ S μ`: scalar extension of a bilinear operation.

The matrix we use for a bilinear map `μ : M →ₗ[R] N →ₗ[R] P` is
`LinearMap.toMatrix (b.tensorProduct c) d (TensorProduct.lift μ)`.
-/

@[expose] public section
noncomputable section

open Function Matrix Module
open scoped TensorProduct Kronecker

variable {i : Type*} [DecidableEq i] [Fintype i]
variable {j : Type*} [DecidableEq j] [Fintype j]
variable {k : Type*} [DecidableEq k] [Fintype k]
variable {l : Type*} [DecidableEq l] [Fintype l]

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {Q : Type*} [AddCommGroup Q] [Module R Q]

namespace LinearMap

variable (σ : R →+* S) (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (e : Basis l R Q)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)

/-- Matrix, sending coefficients through `σ`. -/
def toMatrixOver : Matrix j i S := (toMatrix b c f).map σ

omit [DecidableEq j] in
lemma toMatrix_mulVec_equivFun (x : M) :
    toMatrix b c f *ᵥ b.equivFun x = c.equivFun (f x) :=
  toMatrix_mulVec_repr b c f x

end LinearMap

namespace LinearEquiv
open LinearMap
variable (b : Basis i R M) (c : Basis i R N) (d : Basis i R P)
  (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P)

/-- Coordinates as an invertible matrix. -/
def toGL : GL i R where
  val := toMatrix b c e.toLinearMap
  inv := toMatrix c b e.symm.toLinearMap
  val_inv := by rw [← toMatrix_comp]; simp [toMatrix_id]
  inv_val := by rw [← toMatrix_comp]; simp [toMatrix_id]

@[simp] lemma toGL_symm : toGL c b e.symm = (toGL b c e)⁻¹ :=
  Units.ext rfl

end LinearEquiv


end Ring
