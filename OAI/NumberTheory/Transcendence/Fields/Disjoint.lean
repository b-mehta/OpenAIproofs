module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.FieldTheory.LinearDisjoint
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation


/-! # Algebraic disjointness and linear disjointness

Characterization via differentials and relative change-of-base calculus.
In characteristic zero over an algebraically closed base this agrees with
linear disjointness.
-/

@[expose] public section
noncomputable section

universe u

namespace IntermediateField

open Set Module Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}

open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)

end IntermediateField
