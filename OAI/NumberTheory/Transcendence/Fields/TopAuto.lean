module

public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Automorphisms of the complex field

The orbit of a transcendental remains uncountable if one restricts to
automorphisms close to the identity (pointwise complex topology).

Proof strategy: by fixing all other transcendence-basis elements we reduce to
transcendence degree one. Given transcendental yₙ → x, choose automorphisms σₙ
sending x to yₙ. The σₙ tend to the identity on F(x); a root bound implies they
converge on its algebraic closure along an ultrafilter, to an automorphism τ.
Thus σₙ τ⁻¹ still send x to yₙ and approach the identity as required. We do not
need a countability assumption even on the base F.

Also, absolute Galois elements lift.
-/

@[expose] public section
noncomputable section

open Set Function IntermediateField Filter Polynomial
open scoped Topology

namespace OAI.NumberTheory.Transcendence


theorem Fields.exists_extend_qbar (σ : GQ) :
    ∃ τ : Gal(ℂ/ℚ), ∀ x : qbar, τ x = σ x := by
  apply Fields.exists_extend (qbar.val.comp σ.toAlgHom)
  left
  rw [trdeg_eq_zero]
  exact Cardinal.aleph0_pos

theorem galRes_surjective : Surjective galRes := by
  intro σ
  obtain ⟨τ, hτ⟩ := Fields.exists_extend_qbar σ
  refine ⟨τ, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [coe_galRes, hτ]

end OAI.NumberTheory.Transcendence
