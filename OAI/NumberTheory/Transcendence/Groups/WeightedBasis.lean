module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A coordinate description of a cocharacter

We work with the convention: basis vectors are **columns**, and represent
a weighted basis simply as a pair of a weight vector and a GL element.
`weightedBasisHom` gives the corresponding cocharacter (conjugate of a diagonal).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- A diagonal cocharacter. -/
def weightDiag (w : n → ℤ) : Rˣ →* GL n R :=
  ((diagonalRingHom n R).toMonoidHom.comp
    { toFun := fun x i => (x ^ w i).val
      map_one' := by ext i; simp
      map_mul' := fun x y => by ext i; simp [mul_zpow] }).toHomUnits

variable (w : n → ℤ) (b : GL n R) (x : Rˣ)

lemma weightDiag_val :
    (weightDiag w x).val = diagonal (fun i => (x ^ w i).val) := rfl

end OAI.NumberTheory.Transcendence.Groups
