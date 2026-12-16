module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! # Cold prices as upper prices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {F : Type} [Field F]

/-- Cost of a wire at any price equals distance times log size. -/
theorem price_val_wire {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X F) =
      ↑(dist a b * Real.log (Nat.card X)) := by
  classical
  rw [P.val_wire, Flat.Cap.width_pair]

theorem price_val_wire_le {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] :
    P.val (Layout.wire a b X) (wire X F) ≤
      ↑(dist a b * Real.log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [show wire X F = 0 from Subsingleton.elim .., P.val_zero]
    exact bot_le
  · exact (price_val_wire ..).le

end OAI.NumberTheory.ABC.Cost
