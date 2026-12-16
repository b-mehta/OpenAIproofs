module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorCriterion
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateTensor
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Arithmetic Jacobian estimate in bounded degree

Final deduction: use the conjugacy data to produce an arithmetic limit,
apply the slope tensor bound over the invariant field to the tensor norm
of a differential, and compare the local and global computations.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter MeasureTheory Module OAI.NumberTheory.Transcendence.Arith

section Dimension

variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField

private lemma countable : Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

include E in
private lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]

end Dimension

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
