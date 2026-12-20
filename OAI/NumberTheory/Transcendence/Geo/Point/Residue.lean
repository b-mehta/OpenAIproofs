module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # Residue points

Notation close to `Point.Local`, adapted to field-valued points.
`X.ptRes x` is the canonical point with values in `X.residueField x`.

Also the `Sp` bridges: `Sp.osEquiv`, `Sp.resEquiv` for stalks and
residue fields of affines, compatible with `.ptOs` and `.ptRes`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {K L : Type u} [Field K] [Field L]
variable {R A : Type u} [CommRing R] [CommRing A]

namespace Scheme

/-- Residue ring hom from the stalk. -/
def res (X : Scheme.{u}) (x : X) : X.Os x →+* X.residueField x :=
  (X.residue x).hom

lemma res_surjective (x : X) : Function.Surjective (X.res x) :=
  X.residue_surjective _

/-- The canonical residue point. -/
def ptRes (X : Scheme.{u}) (x : X) : X.pt (X.residueField x) :=
  ⟨X.fromSpecResidueField x⟩

lemma ptRes_def (x : X) : X.ptRes x = (X.ptOs x).map (X.res x) := rfl

namespace Hom

variable (f : X ⟶ Y)

/-- Induced residue field map. -/
def mapRes (x : X) : Y.residueField (f x) →+* X.residueField x :=
  (f.residueFieldMap x).hom

lemma mapRes_res (x : X) (r : Y.Os (f x)) :
    f.mapRes x (Y.res (f x) r) = X.res x (f.mapOs x r) := rfl

lemma pt_ptRes (x : X) :
    f.pt (X.ptRes x) = (Y.ptRes (f x)).map (f.mapRes x) :=
  Scheme.pt.ext (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm

lemma bijective_mapRes_of_surjective {x : X} (hf : Function.Surjective (f.mapOs x)) :
    Function.Bijective (f.mapRes x) := by
  refine ⟨(f.mapRes x).injective, fun k ↦ ?_⟩
  obtain ⟨a, rfl⟩ := res_surjective x k
  obtain ⟨r, rfl⟩ := hf a
  exact ⟨_, f.mapRes_res x r⟩

lemma bijective_mapRes [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapRes x) :=
  f.bijective_mapRes_of_surjective (SurjectiveOnStalks.stalkMap_surjective f x)

end Hom

end Scheme

open Scheme.pt

namespace Sp

local instance (x : Sp R) : (x.asIdeal : Ideal R).IsPrime := x.isPrime

/-- Standard identification of the stalk. -/
def osEquiv (x : Sp R) : (Sp R).Os x ≃+* Localization.AtPrime x.asIdeal :=
  (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv

/-- Standard identification of the residue field. -/
def resEquiv (x : Sp R) : (Sp R).residueField x ≃+* x.asIdeal.ResidueField :=
  (Scheme.Spec.residueFieldIso (.of R) x).commRingCatIsoToRingEquiv

lemma osEquiv_raw (x : Sp R) (r : R) :
    osEquiv x (raw r x) = algebraMap R _ r := by
  apply (osEquiv x).symm.injective
  rw [RingEquiv.symm_apply_apply, raw_eq_germ]
  exact (ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv x) r).symm

lemma osEquiv_ptOs (x : Sp R) (r : R) :
    osEquiv x (((Sp R).ptOs x).toRingHom r) = algebraMap R _ r := by
  rw [← raw_apply, osEquiv_raw]

lemma resEquiv_res (x : Sp R) (r : (Sp R).Os x) :
    resEquiv x ((Sp R).res x r) = IsLocalRing.residue _ (osEquiv x r) := rfl

lemma resEquiv_ptRes (x : Sp R) (r : R) :
    resEquiv x (((Sp R).ptRes x).toRingHom r) = algebraMap R _ r := by
  rw [Scheme.ptRes_def, toRingHom_map, RingHom.comp_apply, resEquiv_res, osEquiv_ptOs]
  rfl

lemma isLocalization_ptOs (x : Sp R) :
    letI := ((Sp R).ptOs x).toRingHom.toAlgebra
    IsLocalization.AtPrime ((Sp R).Os x) (x.asIdeal : Ideal R) := by
  let := ((Sp R).ptOs x).toRingHom.toAlgebra
  let e : (Sp R).Os x ≃ₐ[R] Localization.AtPrime x.asIdeal :=
    { osEquiv x with commutes' := osEquiv_ptOs x }
  exact (IsLocalization.isLocalization_iff_of_algEquiv _ e).mpr inferInstance

end Sp

namespace Scheme.pt

lemma mapRes_comp_pt_ptRes (i : X ⟶ Y) (f : Y ⟶ Sp R) (x : X) :
    (i.mapRes x).comp (f.pt (Y.ptRes (i x))).toRingHom =
      ((i ≫ f).pt (X.ptRes x)).toRingHom := by
  rw [← Sp.toRingHom_map, ← pt_map, ← i.pt_ptRes, pt_comp]

end Scheme.pt

end AlgebraicGeometry
