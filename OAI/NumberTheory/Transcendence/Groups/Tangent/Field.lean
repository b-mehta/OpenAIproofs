module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.DualNumber

/-!
# Tangent vectors at complex points vs field derivations

On the locus of a complex point over a subfield, a tangent vector is
exactly a derivation applied to coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open TrivSqZeroExt
open scoped DualNumber
open Function

section Lift

variable {K : Type} [Field K] [Algebra K ℂ]

variable {X : Type} [HasSigma X] [Preaffine X] {s : Set X} {x : s}

variable [RationalFrame X]

theorem DefinedOver.injective_rpoint_iff (hs : DefinedOver K s) :
    Injective (rpoint K x) ↔ s ⊆ zClosureOver K {x.val} := by
  rw [injective_iff_map_eq_zero, ← Set.image_singleton]
  constructor
  · intro h y hy
    apply (hs.mem_zClosureOver_iff_rcoords (y := ⟨y,hy⟩)).mpr
    intro f hf
    rw [h f (hf x rfl)]
    rfl
  · intro h f hf
    refine Subtype.ext (funext fun y => ?_)
    exact (hs.mem_zClosureOver_iff_rcoords (y := y)).mp (h y.property) f (by simpa using hf)

end Lift

end OAI.NumberTheory.Transcendence.Groups
