module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # Residue points

Notation close to `Point.Local`, adapted to field-valued points.
`X.ptRes x` is the canonical point with values in `X.residueField x`.
`a.evalRes` is the map on residue fields for a field-valued point.

Also the `Sp` bridges: `Sp.osEquiv`, `Sp.resEquiv` for stalks and
residue fields of affines, compatible with `.ptOs` and `.ptRes`.
And field-of-definition criteria, including for pullbacks.

As with maps on stalks, when specifying the point in a dependent
expression such as the domain of `evalRes`, try the primed version
to avoid depending on defeq at non-default transparency.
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

instance (x : X) : IsPreimmersion (X.ptRes x).hom :=
  inferInstanceAs (IsPreimmersion (X.fromSpecResidueField x))

namespace pt

/-- Evaluation on the residue field at a specified point. -/
def evalRes' (a : X.pt K) (x : X) (h : a.support = x) : X.residueField x →+* K :=
  IsLocalRing.ResidueField.lift (R := X.Os x) (a.evalOs' x h)

/-- Evaluation on the residue field. -/
def evalRes (a : X.pt K) : X.residueField a.support →+* K :=
  a.evalRes' _ rfl

lemma evalRes'_comp_res (a : X.pt K) (x : X) (h : a.support = x) :
    (a.evalRes' x h).comp (X.res x) = a.evalOs' x h := rfl

@[simp] lemma ptRes_map_evalRes' (a : X.pt K) (x : X) (h : a.support = x) :
    (X.ptRes x).map (a.evalRes' x h) = a := by
  rw [ptRes_def, map_map, evalRes'_comp_res, ptOs_map_evalOs']

@[simp] lemma ptRes_map_evalRes (a : X.pt K) :
    (X.ptRes a.support).map a.evalRes = a :=
  ptRes_map_evalRes' a _ rfl

lemma eval_eq_evalRes (a : X.pt K) (s : X.Raw) :
    a.eval s = a.evalRes (X.res a.support (s a.support)) := rfl

lemma range_eval (a : X.pt K) : Set.range a.eval = Set.range a.evalRes := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, (eval_eq_evalRes ..).symm⟩
  rintro _ ⟨r, rfl⟩
  obtain ⟨z, rfl⟩ := res_surjective _ r
  obtain ⟨s, _, rfl⟩ := X.exists_regAt z
  exact ⟨s, eval_eq_evalRes ..⟩

lemma range_evalRes' (a : X.pt K) (x : X) (h : a.support = x) :
    Set.range (a.evalRes' x h) = Set.range a.eval := by
  subst x
  exact (range_eval a).symm

/-- Field extension is injective on points. -/
lemma map_field_injective (j : K →+* L) :
    Function.Injective (fun a : X.pt K ↦ a.map j) := by
  intro a b h
  change a.map j = b.map j at h
  refine eq_of_eval a b ?_ (fun s ↦ j.injective ?_)
  · rw [← support_map a j, ← support_map b j, h]
  · rw [← eval_map, ← eval_map, h]

/-- Field of definition criterion, no finiteness hypotheses. -/
lemma exists_map_field_iff (j : K →+* L) (a : X.pt L) :
    (∃ b : X.pt K, b.map j = a) ↔ Set.range a.eval ⊆ Set.range j := by
  constructor
  · rintro ⟨b, rfl⟩ _ ⟨s, rfl⟩
    exact ⟨_, (eval_map ..).symm⟩
  rw [range_eval]
  intro h
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ he ↦ j.injective (congrArg Subtype.val he), j.rangeRestrict_surjective⟩
  let g := a.evalRes.codRestrict j.range fun r ↦ h ⟨r, rfl⟩
  let f := e.symm.toRingHom.comp g
  have hf : j.comp f = a.evalRes := RingHom.ext fun r ↦
    congrArg Subtype.val (e.apply_symm_apply (g r))
  exact ⟨(X.ptRes _).map f, by rw [map_map, hf, ptRes_map_evalRes]⟩

end pt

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

namespace pt

lemma range_eval_pt_subset (f : X ⟶ Y) (a : X.pt K) :
    Set.range (f.pt a).eval ⊆ Set.range a.eval := by
  rintro _ ⟨s, rfl⟩
  exact ⟨_, (eval_pt ..).symm⟩

variable {S : Scheme.{u}} {i : X ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ S} {g : Z ⟶ S}

/-- The residue subfield. -/
def evalField (a : X.pt K) : Subfield K := a.evalRes.fieldRange

lemma coe_evalField (a : X.pt K) : (a.evalField : Set K) = Set.range a.eval :=
  (range_eval _).symm

lemma evalField_pt_le (f : X ⟶ Y) (a : X.pt K) :
    (f.pt a).evalField ≤ a.evalField := by
  rw [← SetLike.coe_subset_coe, coe_evalField, coe_evalField]
  exact range_eval_pt_subset ..

end pt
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

lemma range_evalOs' (a : X.pt K) (x : X) (h : a.support = x) :
    Set.range (a.evalOs' x h) = Set.range a.eval := by
  rw [← evalRes'_comp_res, RingHom.coe_comp, Set.range_comp, (res_surjective _).range_eq,
    Set.image_univ, range_evalRes']

lemma range_evalOs (a : X.pt K) : Set.range a.evalOs = Set.range a.eval :=
  range_evalOs' a _ rfl

lemma mem_evalField_frac (a : X.pt K) (p : R →+* X.Os a.support) (M : Submonoid R)
    (hp : letI := p.toAlgebra; IsLocalization M (X.Os a.support))
    (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.evalOs (p s) ≠ 0 ∧ k = a.evalOs (p r) / a.evalOs (p s) := by
  have he : (a.evalField : Set K) = Set.range a.evalOs := by
    rw [coe_evalField, range_evalOs]
  constructor
  · let := p.toAlgebra
    have : IsLocalization M (X.Os a.support) := hp
    intro hk
    obtain ⟨z, rfl⟩ := he.le hk
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj M z
    have hu : a.evalOs (p s) ≠ 0 := ((IsLocalization.map_units _ s).map a.evalOs).ne_zero
    exact ⟨r, s, hu, (eq_div_iff hu).mpr (by rw [← map_mul]; exact congrArg a.evalOs h)⟩
  · rintro ⟨r, s, -, rfl⟩
    exact a.evalField.div_mem (he.ge ⟨_, rfl⟩) (he.ge ⟨_, rfl⟩)

lemma mem_evalField_sp (a : (Sp R).pt K) (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.toRingHom s ≠ 0 ∧ k = a.toRingHom r / a.toRingHom s := by
  simp only [← Sp.eval_raw]
  simp only [eval_def, Sp.raw_apply]
  exact mem_evalField_frac a _ _ (Sp.isLocalization_ptOs _) k

lemma evalField_eq_sp (a : (Sp R).pt K) :
    a.evalField = Subfield.closure (Set.range a.toRingHom) := by
  refine le_antisymm ?_ (Subfield.closure_le.mpr (by
    rw [coe_evalField]
    rintro _ ⟨r, rfl⟩
    exact ⟨_, Sp.eval_raw ..⟩))
  intro k hk
  obtain ⟨r, s, _, rfl⟩ := (mem_evalField_sp a k).mp hk
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨r, rfl⟩)
    (Subfield.subset_closure ⟨s, rfl⟩)

lemma mapRes_comp_pt_ptRes (i : X ⟶ Y) (f : Y ⟶ Sp R) (x : X) :
    (i.mapRes x).comp (f.pt (Y.ptRes (i x))).toRingHom =
      ((i ≫ f).pt (X.ptRes x)).toRingHom := by
  rw [← Sp.toRingHom_map, ← pt_map, ← i.pt_ptRes, pt_comp]

end Scheme.pt

end AlgebraicGeometry
