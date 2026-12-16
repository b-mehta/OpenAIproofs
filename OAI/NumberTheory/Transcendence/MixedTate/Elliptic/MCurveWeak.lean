module

import Mathlib.NumberTheory.Modular
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Weakly holomorphic modular forms

We use the principal congruence subgroup and impose Laurent expansion
after slashing by each element of SL₂(ℤ); i.e. at each cusp.
The finite-level slash action is written `act k γ f`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups Modular
open scoped Manifold

variable {N M : ℕ} {Γ : Subgroup SL(2, ℤ)} {k l : ℤ} {f g : ℍ → ℂ}

/-! ## Matching Mathlib forms -/

open scoped ModularGroup

/-! ## Finite-level action -/

abbrev Deck (N : ℕ) := SL(2, ZMod N)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
