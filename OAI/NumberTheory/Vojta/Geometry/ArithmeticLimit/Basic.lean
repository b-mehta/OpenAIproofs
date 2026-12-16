module

public import OAI.NumberTheory.Vojta.Geometry.Slope.JacobianControl
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.IsField
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# Limiting globally valued field of rational and algebraic sequences

For countably many algebraic sequences of height `O(h)` as `h → ∞`, we use the product formula
(at every stage) normalized by `h` as a limiting product formula on the field of sequences.
See the construction in the subsequent files of this directory.

To preserve the reduced boundary term, we also record a step size `τ` measuring the
log-price of one prime. On a subfield of rational sequences the resulting GloballyValuedField will satisfy
`LogJac` by the Jacobian estimate.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι F K : Type} [Field F] [Field K]

namespace ArithmeticLimit

/-- Restricted GloballyValuedField on a subfield. -/
def restrict {V : Type} [MeasurableSpace V] (G : GloballyValuedField F V) (σ : K →+* F) :
    GloballyValuedField K V where
  μ := G.μ
  abs v := (G.abs v).comp σ.injective
  nonarch v x y := by
    change G.abs v (σ (x + y)) ≤ _
    rw [map_add]
    exact G.nonarch v _ _
  integrable x := G.integrable (σ x)
  prod_eq x := G.prod_eq (σ x)
  small := G.small.imp (fun (_hc : Countable F) ↦ σ.injective.countable) id

end ArithmeticLimit

end OAI.NumberTheory.Vojta.Geometry
end
end
