module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-!
# System group generators

The generators `X.gen` of a system's group are the holonomies `X.T` and
comparison jumps `X.jump` at automorphisms fixing the base. We record
formulas with respect to tensor operations and set up a way of reading
all these generators from other systems.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-! ## GL operations -/

namespace RSys

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : RSys K I n) (Y : RSys K I m)

/-! ## Jumps and generators under system operations -/

lemma P_mul_jump (σ : GalC) :
    X.P * X.jump σ = twist σ X.P := by
  rw [jump, mul_inv_cancel_left]

end RSys

end OAI.NumberTheory.Transcendence.Groups
