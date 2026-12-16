module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Complex conjugations

We parametrize complex conjugations via all elements of GQ. Over
totally real fields, each belongs to GK. More generally it belongs
to GK exactly if the embedding of K is real.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped ComplexConjugate


/-- Standard complex conjugation on the algebraic numbers. -/
def conjQ : GQ :=
  galRes (Complex.conjAe.restrictScalars ℚ)

@[simp] theorem coe_conjQ (x : qbar) : (conjQ x : ℂ) = conj (x : ℂ) := by
  rw [conjQ, coe_galRes]
  rfl

@[simp] theorem conjQ_mul_self : conjQ * conjQ = 1 := by ext; simp

/-- Complex conjugation with respect to g, regarded as an embedding qbar → ℂ. -/
def archConj (g : GQ) : GQ :=
  g⁻¹ * conjQ * g

@[simp] theorem apply_archConj (g : GQ) (x : qbar) :
    g (archConj g x) = conjQ (g x) := by
  simp [archConj]

@[simp] theorem archConj_mul_self (g : GQ) :
    archConj g * archConj g = 1 := by simp [archConj, mul_assoc, ← mul_assoc conjQ conjQ]

variable (K : IntermediateField ℚ ℂ) [NumberField K]

def archEmb (g : GQ) : K →+* ℂ :=
  (qbar.val.comp (g.toAlgHom.comp (inclQbar K))).toRingHom

theorem archConj_mem_GK_iff (g : GQ) :
    archConj g ∈ GK K ↔ ComplexEmbedding.IsReal (archEmb K g) := by
  rw [mem_GK_iff_incl, ComplexEmbedding.isReal_iff, RingHom.ext_iff]
  apply forall_congr'
  intro x
  rw [← g.injective.eq_iff, apply_archConj, Subtype.ext_iff, coe_conjQ]
  rfl

end OAI.NumberTheory.Transcendence.Arith
