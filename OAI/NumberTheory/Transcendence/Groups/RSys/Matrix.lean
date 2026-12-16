module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

/-- Bundle index types. Unlike `FintypeCat`, remembers both instances, so that
e.g. square matrices have definitionally the expected "one" and multiplication.
Use for quantification/packaging; ordinary declarations can just use unbundled
`(n : Type) [DecidableEq n] [Fintype n]`. -/
structure FI where
  α : Type
  [dec : DecidableEq α]
  [fin : Fintype α]

attribute [instance] FI.dec FI.fin

instance : CoeSort FI Type := ⟨FI.α⟩

/-- Bundle up. -/
abbrev FI.of (n : Type) [DecidableEq n] [Fintype n] : FI := ⟨n⟩

section linear

variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- Direct sum of invertible matrices. -/
def glSum : GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ fromBlocks x.1.val 0 0 x.2.val
      map_one' := fromBlocks_one
      map_mul' := fun x y ↦ by simp [fromBlocks_multiply] }

@[simp]
lemma glSum_val (x : GL m R × GL n R) :
    (glSum x).val = fromBlocks x.1.val 0 0 x.2.val := rfl

/-- Kronecker product of invertible matrices. -/
def glTens : GL m R × GL n R →* GL (m × n) R where
  toFun x := x.1.kronecker x.2
  map_one' := Units.ext one_kronecker_one
  map_mul' x y := Units.ext (mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val)

@[simp]
lemma glTens_val (x : GL m R × GL n R) :
    (glTens x).val = x.1.val ⊗ₖ x.2.val := rfl

/-- Contragredient. -/
def glDual : GL n R →* GL n R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ (x⁻¹).valᵀ
      map_one' := transpose_one
      map_mul' := fun x y ↦ (transpose_mul (y⁻¹).val (x⁻¹).val) }

@[simp]
lemma glDual_val (x : GL n R) : (glDual x).val = (x⁻¹).valᵀ := rfl

/-- Reindexing. -/
def glReindex (e : m ≃ n) : GL m R ≃* GL n R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

@[simp]
lemma glReindex_val (e : m ≃ n) (x : GL m R) :
    (glReindex e x).val = reindex e e x.val := rfl

lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ

lemma map_glTens (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glTens (x, y)) =
      glTens (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  exact map_mul σ _ _

lemma map_glReindex (σ : R →+* S) (e : m ≃ n) (x : GL m R) :
    GeneralLinearGroup.map σ (glReindex e x) = glReindex e (GeneralLinearGroup.map σ x) :=
  rfl

/-- Invertible matrices vs linear automorphisms of column vectors. -/
def glLinear : GL n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)

end linear

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

variable {m n m' n' R : Type*} [CommRing R]

section sum

variable [Fintype m] [Fintype n]

lemma fromBlocks_mulVec_sumElim
    (A : Matrix m' m R) (B : Matrix m' n R) (C : Matrix n' m R) (D : Matrix n' n R)
    (x : m → R) (y : n → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) :=
  fromBlocks_mulVec ..

lemma fromBlocks_mulVec_sumElim_diag
    (A : Matrix m' m R) (D : Matrix n' n R) (x : m → R) (y : n → R) :
    fromBlocks A 0 0 D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (D *ᵥ y) := by
  rw [fromBlocks_mulVec_sumElim, zero_mulVec, zero_mulVec, add_zero, zero_add]

end sum

section tensor

/-- Pure tensors in columns. -/
def vecTensor : (m → R) →ₗ[R] (n → R) →ₗ[R] (m × n → R) :=
  LinearMap.mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..) (fun _ _ _ => funext fun _ => mul_left_comm ..)

section equivalence

variable [Finite m] [Finite n]

variable (m n R) in
/-- Columns with product indexing realize the tensor product of column spaces. -/
def vecTensorEquiv : (m → R) ⊗[R] (n → R) ≃ₗ[R] (m × n → R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun

@[simp]
lemma vecTensorEquiv_tmul (x : m → R) (y : n → R) :
    vecTensorEquiv m n R (x ⊗ₜ[R] y) = vecTensor x y := by
  funext ⟨i, j⟩
  rw [vecTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, Pi.basisFun_repr]
  exact _root_.mul_comm ..

/-- Induct on column vectors using pure tensors. -/
@[elab_as_elim]
lemma vecTensor_induction {motive : (m × n → R) → Prop} (v : m × n → R)
    (tmul : ∀ x y, motive (vecTensor x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive v := by
  obtain ⟨t, rfl⟩ := (vecTensorEquiv m n R).surjective v
  induction t with
  | tmul x y => rw [vecTensorEquiv_tmul]; exact tmul ..
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh

end equivalence

variable [Fintype m] [Fintype n]

lemma dotProduct_vecTensor_vecTensor (x : m → R) (y : n → R) (x' : m → R) (y' : n → R) :
    vecTensor x y ⬝ᵥ vecTensor x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma kronecker_mulVec_vecTensor
    (A : Matrix m' m R) (B : Matrix n' n R) (x : m → R) (y : n → R) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  funext i
  exact dotProduct_vecTensor_vecTensor (A i.1) (B i.2) x y

end tensor

end OAI.NumberTheory.Transcendence.Groups
