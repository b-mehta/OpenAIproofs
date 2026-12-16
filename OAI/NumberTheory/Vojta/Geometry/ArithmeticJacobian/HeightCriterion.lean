module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-!
# Arithmetic Jacobian estimate in bounded degree

The milestone `BoundedDegreeJacobianBound` is stated in terms of function fields; this allows its
proof, using a valuation-wise limit (variant) and a tensor norm over conjugates
(as in [CV]), to be developed independently of the scheme layer.

* The values `J` are logarithmic Jacobians relative to one reference
  determinant.  At a place, choose any one among a fixed finite list of
  these logarithmic Jacobians. We bound the weighted sum of logarithms.
* For the chosen chart only, a penalty is charged if one of the coordinate
  functions is not a unit at a finite place. Regardless of how many
  coordinates are nonunits, the cost is one step `log p / e`, so the cost
  times the local weight is log norm divided by field degree.
* Evaluation on specializing `K` is expressed by `IsEval`, equivalently
  evaluation into the ultraproduct field together with choices of
  representatives. Thus any fixed finite list of nonzero elements of `K`
  eventually specializes to nonzero elements.
* The scale `H` tends to infinity. The fields are allowed to change,
  of bounded degree. The discriminant term has exactly the normalization
  of Theorem A of Main (and `logDiscr`).

This asymptotic Jacobian estimate will be used on a finite system of log
charts to give a proof of Theorem A.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module Filter OAI.NumberTheory.Transcendence.Arith

def step {K : Type} [Field K] [NumberField K] : Place K → ℝ
  | .fin v => Real.log (v.resPrime.val : ℝ) / v.e
  | .inf _ => 0

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
