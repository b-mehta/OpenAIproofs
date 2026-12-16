module

public import OAI.NumberTheory.Transcendence.Arcs.Blocks
public import OAI.NumberTheory.Transcendence.Shared.SL2
public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.Transcendence.Arcs.Pairing

/-! # Acting on the horizontal and vertical period rows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix

variable {ι κ I : Type*}

namespace Blocks

variable (B : Blocks ι I)

/-- Componentwise action of SL₂ on the two period rows. -/
def rows (g : I → G) : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun x i := act (g (B.part i)) (x i)
  map_add' x y := funext fun i => map_add (act (g (B.part i))) (x i) (y i)
  map_smul' r x := funext fun i => map_smul (act (g (B.part i))) r (x i)
  invFun x i := act (g (B.part i))⁻¹ (x i)
  left_inv _ := funext fun _ => act_inv_act ..
  right_inv _ := funext fun _ => act_act_inv ..

end Blocks

end OAI.NumberTheory.Transcendence.Arcs
