module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.Transcendence.Arith

/-- Determinant of the formal Jacobian matrix for the chart N/Z,
after clearing Z² per row. We require **common** denominator Z throughout. -/
def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
