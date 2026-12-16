module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block

/-!
# Block diagonals with uniform index type

GL operation: cf. dependent-index version `OAI.NumberTheory.Transcendence.Groups.glBlock`.
-/

@[expose] public section

namespace Matrix

variable {m n I R S : Type*} [DecidableEq I] [Fintype I] [Semiring R]

lemma mulVec_blockDiagonal [Fintype n] (A : I → Matrix m n R) (x : n × I → R)
    (a : m) (i : I) :
    (blockDiagonal A *ᵥ x) (a, i) = (A i *ᵥ fun b => x (b, i)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

variable [DecidableEq m] [Fintype m]

/-- Finite direct sum of invertible matrices with uniform index type. -/
def glBlockDiagonal : (I → GL m R) →* GL (m × I) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => blockDiagonal fun i => (x i).val
      map_one' := blockDiagonal_one
      map_mul' := fun _ _ => blockDiagonal_mul _ _ }

@[simp] lemma glBlockDiagonal_val (x : I → GL m R) :
    (glBlockDiagonal x).val = blockDiagonal fun i => (x i).val := rfl

@[simp] lemma glBlockDiagonal_inv_val (x : I → GL m R) :
    (glBlockDiagonal x)⁻¹.val = blockDiagonal fun i => (x i)⁻¹.val := rfl

end Matrix
