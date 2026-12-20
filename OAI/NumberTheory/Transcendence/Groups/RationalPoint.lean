module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
public import Mathlib.FieldTheory.IntermediateField.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational point criteria

The fixed-field theorem in characteristic zero identifies the automorphism test
with entrywise membership. Also matrix rationality and splitting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {K : Type} [Field K] [Algebra K ℂ]

theorem isRationalPoint_iff {z : ℂ} :
    IsRationalPoint K z ↔ z ∈ Set.range (algebraMap K ℂ) := by
  constructor
  · intro h
    have : CharZero K := CharZero.of_module ℂ
    exact (Fields.fixed_iff K z).mp (fun σ => h _ (fixes_algEquiv σ))
  · rintro ⟨x,rfl⟩
    exact isRationalPoint_algebraMap x

theorem isRationalPoint_iff_mem {F : IntermediateField K ℂ} {z : ℂ} :
    IsRationalPoint F z ↔ z ∈ F := by
  rw [isRationalPoint_iff]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2, fun h => ⟨⟨_,h⟩, rfl⟩⟩

variable {m n : Type}

end OAI.NumberTheory.Transcendence.Groups
