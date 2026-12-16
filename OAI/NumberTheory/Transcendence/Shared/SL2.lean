module

public import OAI.NumberTheory.Transcendence.Shared.SL2Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Coordinates on SL₂(ℝ)

See `SL2Defs` for conventions. Cartan and Iwasawa decompositions; estimates.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SL2

open Filter Function Set Topology Matrix
open scoped Matrix.Norms.Elementwise Real

variable (g h : G) (t s r : ℝ)

protected lemma mul_apply (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

variable (z : ℂ)

lemma re_act : (act g z).re = g 0 0 * z.re + g 0 1 * z.im := rfl
lemma im_act : (act g z).im = g 1 0 * z.re + g 1 1 * z.im := rfl

lemma act_mul : act (g*h) = (act g).comp (act h) := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;>
    simp only [ContinuousLinearMap.comp_apply, re_act, im_act, SL2.mul_apply] <;> ring

lemma act_mul_apply : act (g*h) z = act g (act h z) := by rw [act_mul]; rfl

@[simp] lemma act_one : act 1 = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;> simp [re_act, im_act]

@[simp] lemma act_inv_act : act g⁻¹ (act g z) = z := by simp [← act_mul_apply]

@[simp] lemma act_act_inv : act g (act g⁻¹ z) = z := by simp [← act_mul_apply]

end OAI.NumberTheory.Transcendence.SL2
