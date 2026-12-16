module

public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.Defs


/-!
# GL equations

Set-theoretic and ideal-theoretic criteria, and base change,
for the ideal `GLRelations`. We allow arbitrary subsets of GL.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial Set

variable {n : Type} [DecidableEq n] [Fintype n]
variable {s t : Set (GL n ℂ)} {x : GL n ℂ}
variable {K : Type} [Field K] [Algebra K ℂ]
variable {R : Type*} [CommRing R] [Algebra R ℂ]

/-! ## Rational regular functions -/

/-! ## Zariski closure -/

theorem mem_zClosureOver_iff_GLRelations :
    x ∈ zClosureOver K s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries

end OAI.NumberTheory.Transcendence.Groups
