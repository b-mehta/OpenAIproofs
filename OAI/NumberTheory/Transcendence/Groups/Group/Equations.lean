module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.Defs

section
-- merged from OAI.NumberTheory.Transcendence.Groups.Group.Coordinates

/-!
# GL coordinates and matrix coefficients

Regular functions on GL are polynomials in matrix and inverse entries;
via moment tensors they're also matrix coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type} [DecidableEq n] [Fintype n]

@[fun_prop]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    fun_prop
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    fun_prop

theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    fun_prop
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)

theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl

theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x

end OAI.NumberTheory.Transcendence.Groups
end

end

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
