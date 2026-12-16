module

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade
public import OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifierSpec
public import OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec

/-!
# Integer twirl

Variant of Tensor.Robust.Twirl. The group exponent M is fixed.
We still mask by a random character, but to keep the result integral
apply an integer-part projection to the mask. Use cyclotomic
interpolation: there is such a projection given by fixed weights on a
set of powers prime to M, so all terms are masks with the original
distribution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Tensor.Robust
open scoped BigOperators

namespace Spin

variable {X : Type} [AddCommGroup X] {L : Layout Plane X}

structure Shift (L : Layout Plane X) : Prop where
  translate (a : X) : L.Local L (· + a)

end Spin

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
