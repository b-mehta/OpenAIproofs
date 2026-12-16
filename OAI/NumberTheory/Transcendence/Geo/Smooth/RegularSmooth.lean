module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.Field

/-!
# Smoothness, dimension and regularity over fields

For essentially finite type local rings over a field: formally smooth
implies regular; converse if residual extension formally smooth, e.g.
over a perfect field. Also `rdim = d + t`, with d the Krull dimension
and t the residual transcendence degree.
-/

@[expose] public section
noncomputable section

open IsLocalRing

namespace RingHom

section Cotangent

variable {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {f : R →+* A} {ι : Type*}

lemma Tangent.exists_jetDual (v : f.Tangent (residue A)) :
    ∃ d : CotangentSpace A →ₗ[ResidueField A] ResidueField A,
      ∀ x : maximalIdeal A, d (jet A x) = v x := by
  let g : maximalIdeal A →ₗ[A] ResidueField A := {
    toFun := fun x => v x
    map_add' := fun _ _ => map_add v _ _
    map_smul' := fun r x => by
      change v (r * x.val) = _
      rw [v.leibniz, (residue_eq_zero_iff _).mpr x.property, zero_mul, add_zero]
      rfl }
  let d := Ideal.Cotangent.lift g (fun x y => by
    change v (x.val * y.val) = 0
    rw [v.leibniz, (residue_eq_zero_iff _).mpr x.property,
      (residue_eq_zero_iff _).mpr y.property, zero_mul, zero_mul, add_zero])
  refine ⟨⟨d.toAddHom, fun c z => ?_⟩, fun x => ?_⟩
  · obtain ⟨r,rfl⟩ := residue_surjective c
    change d (algebraMap _ _ r • z) = algebraMap _ _ r • d z
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  · rfl

lemma FormalCoord.linearIndependent_jet (x : ι → maximalIdeal A)
    (h : f.FormalCoord (fun i => (x i).val)) :
    LinearIndependent (ResidueField A) (fun i => jet A (x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨v,hv⟩ := h.surjective_evalPi (residue A) (fun j => if j = i then 1 else 0)
  obtain ⟨d,hd⟩ := v.exists_jetDual
  have e (j) : d (jet A (x j)) = if j = i then 1 else 0 := (hd _).trans (congrFun hv j)
  simpa [map_smul,e,smul_eq_mul,hi] using congrArg d hg

variable [IsNoetherianRing A]

lemma formalCoord_iff_jet (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hk : ((residue A).comp f).FormallySmooth) (x : ι → maximalIdeal A) :
    f.FormalCoord (fun i => (x i).val) ↔
      LinearIndependent (ResidueField A) (fun i => jet A (x i)) := by
  refine ⟨FormalCoord.linearIndependent_jet x, fun h => ?_⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_formalCoord_ker hf ft residue_surjective
    (Ideal.fg_of_isNoetherianRing _)
  rw [ker_residue] at hm
  let y := fun i => (⟨t i,hm.ge (Ideal.subset_span ⟨i,rfl⟩)⟩ : maximalIdeal A)
  have hy := Ideal.cotangentImage_span_range y
  have hy' : Submodule.span (ResidueField A) (Set.range fun i => jet A (y i)) = ⊤ := by
    rw [← hy]
    change (Ideal.span (Set.range t)).cotangentImage = ⊤
    rw [← hm]
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨a,rfl⟩ := (maximalIdeal A).toCotangent_surjective z
    exact Ideal.mem_cotangentImage.mpr ⟨a,a.property,rfl⟩
  rw [formalCoord_iff_surjective_evalPi hf ft (residue A)]
  intro w
  obtain ⟨ℓ,hℓ⟩ := ((Finsupp.linearCombination _ w).comp h.repr).exists_extend
  obtain ⟨v,hv⟩ := ht.surjective_evalPi (residue A) (fun j => ℓ (jet A (y j)))
  obtain ⟨d,hd⟩ := v.exists_jetDual
  have e : d = ℓ := LinearMap.ext_on hy' (by rintro _ ⟨j,rfl⟩; exact (hd _).trans (congrFun hv j))
  subst d
  refine ⟨v,funext fun i => ?_⟩
  let z : Submodule.span (ResidueField A) (Set.range fun i => jet A (x i)) :=
    ⟨_,Submodule.subset_span ⟨i,rfl⟩⟩
  refine (hd _).symm.trans ((LinearMap.congr_fun hℓ z).trans ?_)
  rw [LinearMap.comp_apply, h.repr_eq_single i z rfl]
  simp

end Cotangent

end RingHom

lemma Algebra.EssFiniteType.exists_local_presentation (R A : Type*) [CommRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] [e : Algebra.EssFiniteType R A] :
    ∃ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) R)) (_ : p.IsPrime)
      (g : Localization.AtPrime p →ₐ[R] A), Function.Surjective g := by
  obtain ⟨T,M,ft,loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra _ _).mp e
  obtain ⟨n,h,sur⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ft
  let f := T.val.comp h
  let p := (maximalIdeal A).comap f
  have hf (z : p.primeCompl) : IsUnit (f z) :=
    of_not_not z.property
  let g : Localization.AtPrime p →ₐ[R] A := IsLocalization.liftAlgHom hf
  refine ⟨n,p,inferInstance,g,fun a => ?_⟩
  obtain ⟨⟨b,s⟩,e⟩ := IsLocalization.surj M a
  obtain ⟨x,rfl⟩ := sur b
  obtain ⟨y,hy⟩ := sur s
  have hu : IsUnit (f y) := by
    rw [AlgHom.comp_apply,hy]
    exact IsLocalization.map_units A s
  let z : p.primeCompl := ⟨y,not_not_intro hu⟩
  refine ⟨IsLocalization.mk' _ x z, (IsLocalization.lift_mk'_spec
    (g := f.toRingHom) hf x _ z).mpr ?_⟩
  change f x = f y * a
  rw [mul_comm, AlgHom.comp_apply (p := y), hy]
  exact e.symm

namespace RingHom

section Quotient

variable {R P A : Type*} [CommRing R] [CommRing P] [CommRing A]
    [IsRegularLocalRing P] {f : R →+* P}

lemma FormallySmooth.quotient_regular [IsLocalRing A]
    (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    {g : P →+* A} (hs : Function.Surjective g) (hg : (g.comp f).FormallySmooth) :
    IsRegularLocalRing A ∧ f.rdim = (ker g).cotangentRank + (g.comp f).rdim := by
  have := IsLocalHom.of_surjective _ hs
  obtain ⟨t,h,he⟩ := hg.exists_formalCoord_ker hf ft hs (Ideal.fg_of_isNoetherianRing _)
  let x := fun i => (⟨t i, le_maximalIdeal (ker_ne_top g) (he.ge (Ideal.subset_span ⟨i,rfl⟩))⟩ :
    maximalIdeal P)
  have hi := h.linearIndependent_jet x
  have he' : ker g = Ideal.span (Set.range fun i => (x i).val) := he
  constructor
  · have : IsRegularLocalRing (P ⧸ ker g) := by rw [he']; exact .quotient_span x hi
    exact .of_ringEquiv (quotientKerEquivOfSurjective hs)
  · rw [he', Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card hi,
      add_comm, ← Nat.card_eq_fintype_card]
    exact h.rdim_quotient ft hs he

end Quotient

section Polynomial

universe u
variable {k : Type u} [Field k] {n : ℕ}

local notation "M" => MvPolynomial (Fin n) k

open AlgebraicGeometry

private lemma polynomial (p : Ideal M) [p.IsPrime] :
    let P := Localization.AtPrime p
    let f := algebraMap k P
    f.FormallySmooth ∧ f.EssFiniteType ∧
      f.rdim = ((residue P).comp f).trdegENat + (embeddingDim P : ℕ∞) := by
  intro P f
  have ec := IsScalarTower.algebraMap_eq k M P
  have hc : f.FormalChart ((algebraMap M P) ∘ MvPolynomial.X) := by
    rw [show f = _ from ec]
    exact (formalChart_X ..).postcomp (formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization p.primeCompl))
  refine ⟨hc.formallySmooth, essFiniteType_algebraMap.mpr ?_, ?_⟩
  · exact Algebra.EssFiniteType.comp k M P
  rw [hc.rdim_eq, Nat.card_fin]
  let x : Sp M := ⟨p,inferInstance⟩
  let g := Sp.map (algebraMap k M)
  have : LocallyOfFiniteType g := HasRingHomProperty.Spec_iff.mpr
    (finiteType_algebraMap.mpr inferInstance)
  have eh := g.height_eq_trdeg x
  have ed := g.height_add_coheight x
  let e : _ ≃+* ResidueField P := Sp.resEquiv x
  have h : (residue P).comp f = e.toRingHom.comp (g.pt ((Sp M).ptRes x)).toRingHom := by
    unfold g f
    rw [Sp.map_pt, Sp.toRingHom_pt, ec]
    ext a
    exact (Sp.resEquiv_ptRes x _).symm
  rw [h, trdegENat_comp_field, trdegENat_of_surjective
    (show Function.Surjective e.toRingHom from e.surjective), add_zero, ← eh]
  have hc' : Order.coheight x = embeddingDim P := by
    rw [← idealHeight_eq_coheight, ← WithBot.coe_eq_coe, WithBot.coe_natCast,
      ← IsRegularLocalRing.dim_eq]
    exact (IsLocalization.AtPrime.ringKrullDim_eq_height p P).symm
  rw [← hc', ← WithBot.coe_eq_coe, ed, topologicalKrullDim_sp,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field k]
  simp

end Polynomial

lemma surjective_residueField_map {P A : Type*} [CommRing P] [CommRing A]
    [IsLocalRing P] [IsLocalRing A] (g : P →+* A) [IsLocalHom g] (hs : Function.Surjective g) :
    Function.Surjective (ResidueField.map g) := by
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨_, ResidueField.map_residue g y⟩

section Field

variable {k A : Type*} [Field k] [CommRing A] {f : k →+* A}

lemma FormallySmooth.regular_dimension [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    IsRegularLocalRing A ∧ (f.rdim : ℕ∞) =
      ((residue A).comp f).trdegENat + embeddingDim A := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType k A := ft
  obtain ⟨n,p,hp,u,hs⟩ := Algebra.EssFiniteType.exists_local_presentation k A
  let P := Localization.AtPrime p
  let r := algebraMap k P
  let g := u.toRingHom
  have hsur : Function.Surjective g := hs
  have he : g.comp r = f := RingHom.ext (fun a => u.commutes a)
  obtain ⟨hr,hft,hd⟩ := polynomial p
  obtain ⟨reg,e⟩ := hr.quotient_regular hft hsur (by rwa [he])
  have := IsLocalHom.of_surjective g hsur
  have hek : (residue A).comp f = (ResidueField.map g).comp ((residue P).comp r) := by
    rw [← he]
    ext
    exact (ResidueField.map_residue g _).symm
  refine ⟨reg, ?_⟩
  rw [hek, trdegENat_comp_field,
    trdegENat_of_surjective (surjective_residueField_map g hsur), add_zero]
  rw [e, he, Nat.cast_add, embeddingDim_eq g hsur, Nat.cast_add, add_left_comm] at hd
  simpa using! hd

lemma FormallySmooth.isRegularLocalRing [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) : IsRegularLocalRing A :=
  (h.regular_dimension ft).1

lemma FormallySmooth.of_perfectField {L : Type*} [Field L] [PerfectField k] {u : k →+* L}
    (ft : u.EssFiniteType) : u.FormallySmooth :=
  letI := u.toAlgebra
  have : Algebra.EssFiniteType k L := ft
  show Algebra.FormallySmooth k L from .of_perfectField

lemma FormallySmooth.dimension_eq [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    (f.rdim : ℕ∞) = ((residue A).comp f).trdegENat + (maximalIdeal A).height :=
  have := h.isRegularLocalRing ft
  (h.regular_dimension ft).2.trans (by rw [(regular_iff A).mp ‹_›])

end Field

end RingHom
