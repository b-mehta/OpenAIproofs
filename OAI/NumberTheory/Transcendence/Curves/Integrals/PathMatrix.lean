module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy
import OAI.NumberTheory.Transcendence.Curves.Punctured
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs

/-!
# Comparison matrices for paths on a punctured line

Take finitely many distinct punctures, with one form `dz/(z-p)` per
puncture. We define an ordinary (non-tangential) comparison matrix in
this de Rham basis by prescribing the rational structure its columns
span, the rational span of path holonomies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set

variable {α : Type} (p : α ↪ ℂ)

/-- Domain of the line punctured at the image of `p`. -/
def poleDomain : Set ℂ := (Set.range p)ᶜ

theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]

theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a

theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl

instance [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)

instance [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance

/-- The alphabet `dz/(z-p)`. -/
def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)

theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl

/-- Punctured-line path holonomy. -/
abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ

end OAI.NumberTheory.Transcendence.Curves
