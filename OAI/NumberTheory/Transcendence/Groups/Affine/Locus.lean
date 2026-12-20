module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.DualNumber
public import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import OAI.NumberTheory.Transcendence.Groups.Affine.Null

section
-- merged from OAI.NumberTheory.Transcendence.Groups.Tangent.Field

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
end
end

end

/-!
# Locus over subfields

A point is generic in an affine set defined over K when its closure over K
is the set. Equivalently evaluation on the rational coordinate algebra is
injective. We prove uniqueness of generic points up to automorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set
open Cardinal hiding univ

variable {K : Type} [Field K]

section

/-- OAI.NumberTheory.Transcendence degree is unchanged on passing to fractions. -/
theorem trdeg_fractions (K A L : Type) [Field K] [CommRing A] [IsDomain A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L] :
    Algebra.trdeg K L = Algebra.trdeg K A := by
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  exact (trdeg_add_eq K A).symm.trans (by rw [trdeg_eq_zero (R := A), add_zero])

variable [Algebra K ℂ]
variable {A : Type} [CommRing A] [Algebra K A]

private theorem conjugate_field {L : Type} [Field L] [Algebra K L]
    (f g : L →ₐ[K] ℂ) (h : Algebra.trdeg K L < ℵ₀) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ a, σ (f a) = g a := by
  obtain ⟨σ,hσ⟩ := Fields.exists_extend (g.comp f.equivFieldRange.symm.toAlgHom)
    (.inl (f.equivFieldRange.trdeg_eq.symm.trans_lt h))
  refine ⟨σ, fun a => (hσ (f.equivFieldRange a)).trans ?_⟩
  exact congrArg g (f.equivFieldRange.symm_apply_apply a)

/-- Any two embeddings of a finite type K-algebra into ℂ are conjugate. -/
theorem conjugate_embeddings [Algebra.FiniteType K A] {f g : A →ₐ[K] ℂ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ a, σ (f a) = g a := by
  have : IsDomain A := Function.Injective.isDomain f hf
  obtain ⟨σ,hσ⟩ := conjugate_field (L := FractionRing A)
    (IsFractionRing.liftAlgHom hf) (IsFractionRing.liftAlgHom hg)
    ((trdeg_fractions K A _).trans_lt trdeg_lt_aleph0_of_finiteType)
  refine ⟨σ, fun a => ?_⟩
  have h := hσ (algebraMap A (FractionRing A) a)
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap,
      IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap] at h
  exact h

end

variable [Algebra K ℂ]
variable {X : Type} [Preaffine X] [HasSigma X] {s : Set X} {ι : Type}

variable [RationalFrame X]

/-! ## Generic points -/

theorem injective_rpoint_locus (K : Type) [Field K] [Algebra K ℂ] (x : X) :
    Function.Injective (rpoint K (⟨x,subset_zClosureOver rfl⟩ : zClosureOver K {x})) :=
  definedOver_zClosureOver.injective_rpoint_iff.mpr (Subset.refl _)

variable [ZFiniteType X]

theorem DefinedOver.rpoint_conjugate (hs : DefinedOver K s) [ZSeparated s]
    {x y : s} (hx : Function.Injective (rpoint K x)) (hy : Function.Injective (rpoint K y)) :
    ∃ σ : GalC, Fixes σ K ∧ twist σ x.val = y.val := by
  have := hs.finiteType_rcoords
  obtain ⟨σ,hσ⟩ := conjugate_embeddings hx hy
  let z : s := ⟨_, hs _ (fixes_algEquiv σ) x.prop⟩
  have hz : z = y := rpoint_injective (K := K) <| AlgHom.ext fun f =>
    ((rationalOn_rcoord f).twist_eq (fixes_algEquiv σ) (x := x) (x' := z) rfl).symm.trans (hσ f)
  exact ⟨_,fixes_algEquiv σ, congrArg Subtype.val hz⟩

theorem zClosureOver_singleton_eq_iff [ZSeparated X] {x y : X} :
    zClosureOver K {x} = zClosureOver K {y} ↔
      ∃ σ : GalC, Fixes σ K ∧ twist σ x = y := by
  constructor
  · intro h
    have hy : y ∈ zClosureOver K {x} := h.ge (subset_zClosureOver rfl)
    exact definedOver_zClosureOver.rpoint_conjugate (injective_rpoint_locus K x)
      (y := ⟨y,hy⟩) (definedOver_zClosureOver.injective_rpoint_iff.mpr h.le)
  · rintro ⟨σ,hσ,rfl⟩
    exact (zClosureOver_singleton_eq_of_twist hσ).symm

end OAI.NumberTheory.Transcendence.Groups
