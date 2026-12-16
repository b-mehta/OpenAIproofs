module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs

/-!
# Normalizing in an extension field

Over a field of characteristic zero we show normalization of a scheme
locally of finite type in a finitely generated field is finite. It's
normal; hence, in dimension at most one, smooth.

Main results here:
* `Scheme.Hom.finite_fromNormalization`, `normal_normalization`,
  `smooth_fromNormalization_comp` and `essFiniteType_of_residue`.

Along the way:
* `IntermediateField.fg_of_essFiniteType` via effective descent
  (field recovered as a tensor equalizer) and Noetherianity.
* `RingHom.IsIntegral.finite_of_into_field` by Noether normalization.
* `strictMono_of_locallyQuasiFinite`, `dim_le_of_locallyQuasiFinite` and
  `smooth_of_dim_le_one` for normal schemes.
-/

@[expose] public section

open scoped TensorProduct

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open Algebra.TensorProduct

/-- Intermediate fields of finitely generated extensions are finitely generated. -/
theorem fg_of_essFiniteType [Algebra.EssFiniteType k K] (E : IntermediateField k K) :
    E.FG := by
  let d := includeLeftSubRight k K
  have := Algebra.EssFiniteType.isNoetherianRing K (K ⊗[k] K)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (isNoetherian_def.mp inferInstance (Ideal.span (d '' E)))
  choose x hx dx using fun i : s => hs i.property
  let F := adjoin k (Set.range x)
  refine fg_def.mpr ⟨_, Set.finite_range x, le_antisymm
    (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx)) fun y hy => ?_⟩
  let g := mapOfCompatibleSMul F k K K K
  have hc (z) : d z ∈ RingHom.ker g ↔ z ∈ F := by
    simp only [RingHom.mem_ker, d, g, includeLeftSubRight_apply,
      map_sub, mapOfCompatibleSMul_tmul]
    rw [← includeLeftSubRight_apply, Algebra.IsEffective.of_faithfullyFlat F K z]
    change (∃ a : F, a.val = z) ↔ _
    simp
  have hk : Ideal.span (d '' E) ≤ RingHom.ker g := by
    rw [Ideal.span, he, Submodule.span_le]
    intro i hi
    change (⟨i, hi⟩ : s).val ∈ RingHom.ker g
    rw [← dx ⟨i, hi⟩, hc]
    exact subset_adjoin k _ (Set.mem_range_self _)
  exact (hc _).mp (hk (Ideal.subset_span ⟨_, hy, rfl⟩))

lemma finite_algebraicClosure (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] :
    Module.Finite k (algebraicClosure k K) := by
  have := essFiniteType_iff.mpr (fg_of_essFiniteType (algebraicClosure k K))
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end IntermediateField

open Function

namespace RingHom.IsIntegral
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

private theorem finite_aux
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Algebra A B] [Algebra A K] [Algebra.IsIntegral A B] [Algebra.EssFiniteType A K]
    (hi : Injective (algebraMap A K)) (g : B →ₐ[A] K) (hg : Injective g) :
    Module.Finite A B := by
  let F := FractionRing A
  let := (IsFractionRing.lift (K := F) hi).toAlgebra
  have : IsScalarTower A F K := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hi x).symm
  have := Algebra.EssFiniteType.of_comp A F K
  have := IntermediateField.finite_algebraicClosure F K
  let E := algebraicClosure F K
  have := IsIntegralClosure.finite A F E (integralClosure A E)
  let g' : B →ₐ[A] E := g.codRestrict (E.toSubalgebra.restrictScalars A) fun b =>
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := A) b).map g).tower_top.isAlgebraic)
  let g'' := g'.codRestrict (integralClosure A E) fun b =>
    (Algebra.IsIntegral.isIntegral (R := A) b).map g'
  exact .of_injective g''.toLinearMap fun _ _ h => hg (congrArg (fun b => b.val.val) h)

private theorem finite_normal
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    {f : A →+* B} {g : B →+* K} (hf : f.IsIntegral) (hg : Injective g) (hi : Injective f)
    (he : (g.comp f).EssFiniteType) :
    f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  have : Algebra.EssFiniteType A K := he
  exact finite_aux (hg.comp hi) ⟨g, fun _ => rfl⟩ hg

variable {k : Type*} [Field k] [CharZero k]

theorem finite_of_into_field {f : A →+* B} (hf : f.IsIntegral) {g : B →+* K}
    {u : k →+* A} (hu : u.FiniteType) (hg : Injective g)
    (he : (g.comp (f.comp u)).EssFiniteType) :
    f.Finite := by
  let Y := f.range
  let i := Y.subtype
  have hi : i.IsIntegral := tower_top (f := f.rangeRestrict) i hf
  let := (f.rangeRestrict.comp u).toAlgebra
  have := (g.comp i).domain_nontrivial
  have hf' : f.rangeRestrict.Finite := .of_surjective _ f.rangeRestrict_surjective
  have : Algebra.FiniteType k Y := hf'.to_finiteType.comp hu
  obtain ⟨s, a, ha, ha'⟩ := exists_integral_inj_algHom_of_fg k Y
  suffices i.Finite from this.comp hf'
  apply Finite.of_comp_finite (f := a.toRingHom)
  apply finite_normal (RingHom.IsIntegral.trans _ _ ha' hi) hg (Subtype.val_injective.comp ha)
  apply EssFiniteType.of_comp (algebraMap k _)
  rw [RingHom.comp_assoc, RingHom.comp_assoc,
    show a.toRingHom.comp (algebraMap k _) = algebraMap k Y from RingHom.ext a.commutes]
  exact he

end RingHom.IsIntegral
