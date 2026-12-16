module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Algebra.Rat

/-!
# Polynomial relations on matrices

We use entries of a matrix and of its inverse in polynomial equations. This file
introduces the convention `glEntries`, evaluation, and `GLRelations`. We include
an application to equations for schematic closures of subvarieties of GL.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coordinates on GL. False for matrix entries and true for inverse entries. -/
def glEntries (g : GL n R) : Bool × n × n → R
  | (false, i, j) => g.val i j
  | (true, i, j) => (g⁻¹).val i j

lemma glEntries_map (φ : R →+* S) (g : GL n R) :
    glEntries (GeneralLinearGroup.map φ g) = φ ∘ glEntries g := by
  funext ⟨b, i, j⟩
  cases b <;> rfl

lemma aeval_glEntries_map {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : GL n R) (p : MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p) := by
  rw [glEntries_map, comp_aeval_apply]
  rfl

lemma aeval_glEntries_map_int (φ : R →+* S) (g : GL n R)
    (p : MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p

/-- Ideal of polynomial relations cutting out a set's affine closure over `K`. -/
def GLRelations (K : Type*) [CommRing K] [Algebra K ℂ] (s : Set (GL n ℂ)) :
    Ideal (MvPolynomial (Bool × n × n) K) where
  carrier := {p | ∀ g ∈ s, aeval (glEntries g) p = 0}
  add_mem' ha hb g hg := by rw [_root_.map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := _root_.map_zero _
  smul_mem' p _ h g hg := by rw [smul_eq_mul, _root_.map_mul, h g hg, mul_zero]

end OAI.NumberTheory.Transcendence.Groups
