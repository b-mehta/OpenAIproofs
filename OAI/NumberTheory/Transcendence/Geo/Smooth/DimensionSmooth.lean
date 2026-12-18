module

public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.Field
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Smooth.Regular

/-!
# Regular local rings: parameters, domains and quotients

`IsLocalRing.embeddingDim` is embedding dimension, the dimension of
`CotangentSpace`. `Ideal.cotangentImage` is the image of an ideal in
this vector space. Its dimension counts the independent linear
constraints on tangent vectors; for a quotient of a Noetherian local ring
it is exactly the drop in embedding dimension.

* A quotient of a regular local ring by equations independent in m/m²
  is regular of the predicted dimension.
* `IsRegularLocalRing.isDomain`.
* A regular quotient of a regular local ring is cut out by
  equations independent in m/m².
-/

@[expose] public section
noncomputable section

open IsLocalRing

section
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {ι : Type*}

/-- Embedding dimension, intended for Noetherian local rings. -/
def IsLocalRing.embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (CotangentSpace R)

/-- Represent a local equation in the cotangent space. -/
abbrev IsLocalRing.jet (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal R →ₗ[R] CotangentSpace R :=
  (maximalIdeal R).toCotangent

namespace Ideal

/-- Image of an ideal in m/m² (if I=⊤, use m). -/
def cotangentImage (I : Ideal R) : Submodule (IsLocalRing.ResidueField R) (CotangentSpace R) :=
  Submodule.span _ ((Submodule.comap (maximalIdeal R).subtype I).map (jet R) : Set (CotangentSpace R))

lemma restrictScalars_cotangentImage (I : Ideal R) :
    I.cotangentImage.restrictScalars R =
      (Submodule.comap (maximalIdeal R).subtype I).map (jet R) := by
  rw [cotangentImage, Submodule.restrictScalars_span, Submodule.span_eq]
  exact residue_surjective

lemma mem_cotangentImage {I : Ideal R} {v : CotangentSpace R} :
    v ∈ I.cotangentImage ↔ ∃ x : maximalIdeal R, x.val ∈ I ∧ jet R x = v := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_cotangentImage]
  rfl

abbrev cotangentRank (I : Ideal R) :=
  Module.finrank (IsLocalRing.ResidueField R) I.cotangentImage

lemma cotangentImage_span (s : Set (maximalIdeal R)) :
    (span ((maximalIdeal R).subtype '' s)).cotangentImage =
      Submodule.span _ (jet R '' s) := by
  apply Submodule.restrictScalars_injective R
  rw [restrictScalars_cotangentImage, span, ← Submodule.map_span,
    Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
    Submodule.restrictScalars_span, Submodule.map_span]
  exact residue_surjective

lemma cotangentImage_span_range (x : ι → maximalIdeal R) :
    (span (Set.range fun i => (x i).val)).cotangentImage =
      Submodule.span _ (Set.range fun i => jet R (x i)) := by
  simpa only [← Set.range_comp] using! cotangentImage_span (Set.range x)

lemma cotangentRank_span_singleton {x : R}
    (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2) :
    (span {x}).cotangentRank = 1 := by
  let v : maximalIdeal R := ⟨x,hx⟩
  have e := cotangentImage_span ({v})
  rw [Set.image_singleton, Set.image_singleton] at e
  rw [cotangentRank, show x = (maximalIdeal R).subtype v from rfl, e]
  exact finrank_span_singleton ((toCotangent_eq_zero _ v).not.mpr hx')

end Ideal

namespace IsLocalRing

private lemma jet_length (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (CotangentSpace R) = embeddingDim R := by
  rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank]
  rfl

lemma embeddingDim_eq [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    embeddingDim R = (RingHom.ker f).cotangentRank + embeddingDim S := by
  let := f.toAlgebra
  have halg : Function.Surjective (algebraMap R S) := hf
  have he : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R :=
    ((local_hom_TFAE _).out 1 5).mp (IsLocalHom.of_surjective _ halg)
  have hk : RingHom.ker (algebraMap R S) ≤ maximalIdeal R := by
    rw [← he]
    exact Ideal.comap_mono bot_le
  have he' := he.trans (sup_eq_right.mpr hk).symm
  let T := (RingHom.ker f).cotangentImage
  have hlen := Module.length_eq_add_of_exact (T.restrictScalars R).subtype _
    (Submodule.injective_subtype _) (Ideal.mapCotangent_surjective_of_comap_eq halg he') (by
      rw [LinearMap.exact_iff, Ideal.mapCotangent_ker_of_surjective halg he',
        Submodule.range_subtype, inf_eq_left.mpr hk]
      exact (Ideal.restrictScalars_cotangentImage _).symm)
  change _ = Module.length R T + Module.length R (CotangentSpace S) at hlen
  rw [jet_length, Module.length_eq_of_surjective (M := CotangentSpace S) halg, jet_length,
    Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank] at hlen
  exact_mod_cast hlen

lemma embeddingDim_quotient [IsNoetherianRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    embeddingDim R = I.cotangentRank + embeddingDim (R ⧸ I) := by
  haveI : IsNoetherianRing (R ⧸ I) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [embeddingDim_eq (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, Ideal.mk_ker]

lemma embeddingDim_quotient_singleton [IsNoetherianRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    embeddingDim R = 1 + embeddingDim (R ⧸ Ideal.span {x}) := by
  rw [embeddingDim_quotient (Ideal.span {x}), Ideal.cotangentRank_span_singleton hx hx']

lemma embeddingDim_eq_spanFinrank (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : embeddingDim R = (maximalIdeal R).spanFinrank :=
  (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace _).symm

lemma height_le_embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    (maximalIdeal R).height ≤ embeddingDim R := by
  rw [embeddingDim_eq_spanFinrank]
  exact Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top'

lemma regular_iff (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsRegularLocalRing R ↔ (maximalIdeal R).height = embeddingDim R := by
  rw [isRegularLocalRing_iff R, ← maximalIdeal_height_eq_ringKrullDim,
    embeddingDim_eq_spanFinrank, ← WithBot.coe_natCast, WithBot.coe_eq_coe]
  exact eq_comm

lemma height_le_height_add_spanFinrank [IsNoetherianRing R]
    (f : R →+* S) (hf : Function.Surjective f) :
    (maximalIdeal R).height ≤ (maximalIdeal S).height + (RingHom.ker f).spanFinrank := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_natCast,
    maximalIdeal_height_eq_ringKrullDim (R := S),
    ← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)]
  exact height_le_ringKrullDim_quotient_add_spanFinrank
    (le_maximalIdeal (RingHom.ker_ne_top f))

lemma quotient_of_ne_top (I : Ideal R) (h : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.mpr h
  exact .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end IsLocalRing

end

namespace IsRegularLocalRing

variable {ι : Type*} {R S : Type*} [CommRing R] [CommRing S]

variable [IsRegularLocalRing R]

lemma of_surjective [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (h : (RingHom.ker f).spanFinrank ≤ (RingHom.ker f).cotangentRank) :
    IsRegularLocalRing S := by
  have := isNoetherianRing_of_surjective R S f hf
  rw [regular_iff]
  refine le_antisymm (height_le_embeddingDim _) ?_
  have g := height_le_height_add_spanFinrank f hf
  rw [(regular_iff _).mp ‹_›, embeddingDim_eq f hf, Nat.cast_add, add_comm] at g
  exact (ENat.add_le_add_iff_right (by simp)).mp
    (g.trans (add_le_add le_rfl (Nat.cast_le.mpr h)))

lemma quotient (I : Ideal R) (hI : I ≠ ⊤) (h : I.spanFinrank ≤ I.cotangentRank) :
    IsRegularLocalRing (R ⧸ I) := by
  have := quotient_of_ne_top _ hI
  apply of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

lemma quotient_singleton {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  apply quotient _ (ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  rw [Ideal.cotangentRank_span_singleton hx hx', ← Set.ncard_singleton x]
  exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)

lemma quotient_span [Finite ι] (x : ι → maximalIdeal R)
    (h : LinearIndependent (ResidueField R) (fun i => jet R (x i))) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range fun i => (x i).val)) := by
  let := Fintype.ofFinite ι
  apply quotient _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => (x i).property)))
  rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card h]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

end IsRegularLocalRing

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma embeddingDim_eq_zero_iff : embeddingDim R = 0 ↔ IsField R :=
  finrank_cotangentSpace_eq_zero_iff

lemma exists_jet_avoiding (hR : ¬ IsField R) (s : Set (Ideal R))
    (hs : s.Finite) (hp : ∀ p ∈ s, p.IsPrime)
    (hne : maximalIdeal R ∉ s) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ s, x ∉ p := by
  let m := maximalIdeal R
  let q := m^2
  have hmq : ¬ m ≤ q := by
    intro h
    have : m = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m m.fg_of_isNoetherianRing
        (by simpa [q,sq] using h)
        (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    exact hR (isField_iff_maximalIdeal_eq.mpr this)
  have h : ¬ (m : Set R) ⊆ ⋃ p ∈ insert q s, (p : Set R) := by
    rw [Ideal.subset_union_prime_finite (hs.insert _) (f := fun p => p) q q
      (fun i hi hi' _ => hp i (Or.resolve_left hi hi'))]
    rintro ⟨p, rfl|hp', hmp⟩
    · exact hmq hmp
    · exact hne ((maximalIdeal.isMaximal R).eq_of_le (hp _ hp').ne_top hmp ▸ hp')
  simpa [Set.subset_def,q,m] using h

end IsLocalRing

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

lemma exists_parameter (hR : ¬ IsField R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  refine exists_jet_avoiding R hR _ (Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥)
    (fun p hp => hp.1.1) ?_
  rw [← Ideal.height_eq_zero_iff, (regular_iff R).mp ‹_›, Nat.cast_eq_zero,
    embeddingDim_eq_zero_iff]
  exact hR

/-- Regular local rings are domains. Not an instance, to avoid loops. -/
theorem isDomain : IsDomain R := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R with
  | ind n IH =>
    by_cases hR : IsField R
    · exact hR.isDomain
    obtain ⟨x,hx,hx',hav⟩ := exists_parameter R hR
    let J := Ideal.span ({x} : Set R)
    have : IsRegularLocalRing (R ⧸ J) := quotient_singleton hx hx'
    have hlt : embeddingDim (R ⧸ J) < n := by
      rw [← hn, embeddingDim_quotient_singleton x hx hx']
      exact Nat.lt_add_of_pos_left Nat.one_pos
    have dom := IH _ hlt (R ⧸ J) rfl
    have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp dom
    obtain ⟨p,hp,hpJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ J)
    have hp0 : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        p.fg_of_isNoetherianRing _ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hpJ ha)
      exact Ideal.mul_mem_mul hx ((hp.1.1.mem_or_mem ha).resolve_left (hav _ hp))
    have : NoZeroDivisors R :=
      ⟨fun {a b} e => (show (⊥ : Ideal R).IsPrime from hp0 ▸ hp.1.1).mem_or_mem e⟩
    exact NoZeroDivisors.to_isDomain _

lemma dim_eq : ringKrullDim R = embeddingDim R := by
  rw [← maximalIdeal_height_eq_ringKrullDim, (regular_iff R).mp ‹_›, WithBot.coe_natCast]

variable {R} {S : Type*} [CommRing S] [IsRegularLocalRing S]

lemma injective_of_embeddingDim_le (f : R →+* S) (hf : Function.Surjective f)
    (h : embeddingDim R ≤ embeddingDim S) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
  by_contra hne
  have := isDomain R
  have g := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_iff_ne_zero.mpr hne) hx
  rw [dim_eq, dim_eq] at g
  have : embeddingDim S + 1 ≤ embeddingDim R := by exact_mod_cast g
  omega

lemma ker_eq_span {ι : Type*} [Finite ι] (f : R →+* S) (hf : Function.Surjective f)
    (x : ι → maximalIdeal R) (hx : ∀ i, f (x i) = 0)
    (hli : LinearIndependent (ResidueField R) (fun i => jet R (x i)))
    (hc : Nat.card ι = (RingHom.ker f).cotangentRank) :
    RingHom.ker f = Ideal.span (Set.range fun i => (x i).val) := by
  let J := Ideal.span (Set.range fun i => (x i).val)
  have hle : J ≤ RingHom.ker f := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  have : IsRegularLocalRing (R ⧸ J) := quotient_span x hli
  let g := Ideal.Quotient.lift J f hle
  have hg : Function.Surjective g := by
    rintro y
    obtain ⟨a,rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk J a,rfl⟩
  let := Fintype.ofFinite ι
  have hd : embeddingDim (R ⧸ J) = embeddingDim S := by
    have e : J.cotangentRank = (RingHom.ker f).cotangentRank := by
      rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card hli,
        ← Nat.card_eq_fintype_card, hc]
    have h₁ := embeddingDim_eq f hf
    have h₂ := embeddingDim_quotient J
    omega
  refine le_antisymm (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp ?_) hle
  exact injective_of_embeddingDim_le g hg hd.le (ha.trans (map_zero g).symm)

end IsRegularLocalRing
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth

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
end
end

end

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

@[expose] public section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

lemma height_maximalIdeal_os (x : X) :
    (maximalIdeal (X.Os x)).height = Order.coheight x := by
  rw [← WithBot.coe_eq_coe, maximalIdeal_height_eq_ringKrullDim]
  exact ringKrullDim_stalk_eq_coheight x

namespace Hom

section Relative
variable {f : X ⟶ Y}

lemma Coord.linearIndependent_jet (z : ι → maximalIdeal (X.Os x))
    (h : f.Coord x (fun i => (z i).val)) :
    LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) :=
  h.formal.linearIndependent_jet z

end Relative

section Affine

variable {f : X ⟶ Sp R}

lemma smoothAt_affine_iff :
    f.SmoothAt x ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormallySmooth := by
  rw [← coord_empty (z := Empty.elim), Sp.coord_iff, RingHom.formalCoord_empty]

lemma SmoothAt.formal_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.FormallySmooth :=
  (smoothAt_affine_iff.mp h).2

set_option backward.isDefEq.respectTransparency false in
lemma FPAt.essFiniteType_affine (h : f.FPAt x) :
    (f.pt (X.ptOs x)).toRingHom.EssFiniteType := by
  rw [Sp.toRingHom_pt_ptOs]
  refine RingHom.EssFiniteType.comp ?_ h.essFiniteType
  let p : PrimeSpectrum R := f x
  let := p.isPrime
  let := ((Sp R).ptOs (f x)).toRingHom.toAlgebra
  have : IsLocalization p.asIdeal.primeCompl _ := Sp.isLocalization_ptOs (f x)
  exact Algebra.EssFiniteType.of_isLocalization _ p.asIdeal.primeCompl

lemma SmoothAt.rdim_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.rdim = f.rdim x := by
  obtain ⟨z,hz⟩ := h.exists_chart
  rw [(Sp.chart_iff.mp hz).2.rdim_eq, Nat.card_fin]

lemma res_comp_affine (f : X ⟶ Sp R) (x : X) :
    (IsLocalRing.residue (X.Os x)).comp (f.pt (X.ptOs x)).toRingHom =
      (f.pt (X.ptRes x)).toRingHom := by
  rw [ptRes_def, pt.pt_map, Sp.toRingHom_map]
  rfl

lemma FPAt.essFiniteType_res (h : f.FPAt x) :
    (f.pt (X.ptRes x)).toRingHom.EssFiniteType := by
  rw [← res_comp_affine]
  exact h.essFiniteType_affine.comp
    (RingHom.FiniteType.of_surjective _ IsLocalRing.residue_surjective).essFiniteType

end Affine

section Field

variable {f : X ⟶ Sp k}

lemma SmoothAt.isRegularLocalRing (h : f.SmoothAt x) :
    IsRegularLocalRing (X.Os x) :=
  h.formal_affine.isRegularLocalRing h.fpAt.essFiniteType_affine

lemma SmoothAt.isDomain (h : f.SmoothAt x) :
    IsDomain (X.Os x) :=
  have := h.isRegularLocalRing
  IsRegularLocalRing.isDomain _

lemma SmoothAt.coord_iff_jet [PerfectField k] (h : f.SmoothAt x)
    (z : ι → maximalIdeal (X.Os x)) :
    f.Coord x (fun i => (z i).val) ↔
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) := by
  have := h.isRegularLocalRing
  rw [Sp.coord_iff, and_iff_right h.fpAt, RingHom.formalCoord_iff_jet h.formal_affine
      h.fpAt.essFiniteType_affine]
  rw [res_comp_affine]
  exact .of_perfectField h.fpAt.essFiniteType_res

lemma SmoothAt.rdim_eq_resTrdeg_add_coheight (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = f.resTrdeg x + Order.coheight x := by
  have h' := h.formal_affine.dimension_eq h.fpAt.essFiniteType_affine
  rwa [h.rdim_affine, height_maximalIdeal_os, res_comp_affine] at h'

variable [LocallyOfFiniteType f]

lemma SmoothAt.rdim_eq (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = Order.height x + Order.coheight x := by
  rw [f.height_eq_resTrdeg]
  exact h.rdim_eq_resTrdeg_add_coheight

lemma SmoothAt.rdim_eq_of_irreducible [IrreducibleSpace X] (h : f.SmoothAt x) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X := by
  rw [← WithBot.coe_natCast,h.rdim_eq]
  exact f.height_add_coheight_of_irreducible x

end Field

end Hom

section Components

open TopologicalSpace Topology

/-- Domain stalk gives a unique largest generization. -/
lemma exists_top_ge (x : X) [IsDomain (X.Os x)] :
    ∃ η : X, x ≤ η ∧ ∀ y, x ≤ y → y ≤ η := by
  let i : Sp (X.Os x) ⟶ X := (X.ptOs x).hom
  have hr (y : X) : y ∈ Set.range i ↔ x ≤ y := Set.ext_iff.mp range_fromSpecStalk y
  refine ⟨i ⊤,(hr _).mp (Set.mem_range_self _),fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := (hr y).mpr hy
  exact (show (⊤ : Sp _) ⤳ z from (show z ≤ ⊤ from le_top)).map i.continuous

lemma le_max_of_ge [IsDomain (X.Os x)]
    {y η : X} (hy : x ≤ y) (hη : x ≤ η) (hm : IsMax η) : y ≤ η := by
  obtain ⟨_,_,htop⟩ := exists_top_ge x
  exact (htop y hy).trans (hm (htop η hη))

lemma isMax_iff_generic : IsMax x ↔ x ∈ genericPoints X := by
  refine ⟨fun hm => ⟨isIrreducible_singleton.closure, ?_⟩, fun h y hy =>
    specializes_iff_closure_subset.mpr (h.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hy))⟩
  intro s hs hx
  have he : closure {hs.genericPoint} = closure s := hs.isGenericPoint_genericPoint_closure
  have hle : x ≤ hs.genericPoint :=
    specializes_iff_closure_subset.mpr (hx.trans (subset_closure.trans he.ge))
  exact subset_closure.trans (he.ge.trans (specializes_iff_closure_subset.mp (hm hle)))

lemma component_iff {s : Set X} :
    s ∈ irreducibleComponents X ↔ ∃ η, IsMax η ∧ closure {η} = s := by
  constructor
  · intro h
    have e := h.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ h)
    exact ⟨_,isMax_iff_generic.mpr (show closure _ ∈ _ from e ▸ h),e⟩
  · rintro ⟨η,hη,rfl⟩; exact isMax_iff_generic.mp hη

open OAI.NumberTheory.Transcendence.Spectral in
lemma mem_closure_open_iff [IsLocallyNoetherian X] {s : Set X} (hs : IsOpen s) :
    x ∈ closure s ↔ ∃ y ∈ s, x ≤ y := by
  refine ⟨?_,fun ⟨y,hy,hxy⟩ => (show y ⤳ x from hxy).mem_closed isClosed_closure
    (subset_closure hy)⟩
  intro hx
  obtain ⟨i,a,rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  have : IsNoetherian (X.affineCover.X i) := {}
  have : SpectralSpace (X.affineCover.X i) := ⟨⟩
  have ha : a ∈ closure (f ⁻¹' s) := by
    rw [← f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
    exact hx
  obtain ⟨b,hb,h⟩ := (isPatchClosed_of_isOpen (hs.preimage f.continuous)
    (NoetherianSpace.isCompact _)).mem_closure_iff.mp ha
  exact ⟨_,hb,h.map f.continuous⟩

variable [IsLocallyNoetherian X]

lemma mem_interior_closed_iff {s : Set X} (hs : IsClosed s) :
    x ∈ interior s ↔ ∀ y, x ≤ y → y ∈ s := by
  rw [← Set.notMem_compl_iff, ← closure_compl, mem_closure_open_iff hs.isOpen_compl]
  simp only [Set.mem_compl_iff, not_exists]
  exact forall_congr' fun _ => by tauto

lemma mem_interior_component [IsDomain (X.Os x)] {s : Set X}
    (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    x ∈ interior s := by
  obtain ⟨η,hη,rfl⟩ := component_iff.mp hs
  exact (mem_interior_closed_iff isClosed_closure).mpr fun y hy =>
    specializes_iff_mem_closure.mp (le_max_of_ge hy (specializes_iff_mem_closure.mpr hx) hη)

lemma isClopen_component (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) : IsClopen s := by
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ hx =>
    mem_interior_iff_mem_nhds.mp (mem_interior_component hs hx)
  exact ⟨isClosed_of_mem_irreducibleComponents _ hs, ho⟩

lemma connectedComponent_eq (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    _root_.connectedComponent x = s :=
  ((isClopen_component h hs).connectedComponent_subset hx).antisymm
    (hs.1.2.isPreconnected.subset_connectedComponent hx)

lemma isIntegral_of_domain [ConnectedSpace X] (h : ∀ x, IsDomain (X.Os x)) :
    IsIntegral X := by
  have : IrreducibleSpace X := by
    let x : X := Classical.ofNonempty
    have he := (isClopen_component h (irreducibleComponent_mem_irreducibleComponents x)).eq_univ
      isIrreducible_irreducibleComponent.1
    apply (irreducibleSpace_def _).mpr
    show IsIrreducible Set.univ
    rw [← he]
    exact isIrreducible_irreducibleComponent
  have : IsReduced X := @isReduced_of_isReduced_stalk X fun x =>
    inferInstanceAs (_root_.IsReduced (X.Os x))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Components

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isRegularLocalRing (x : X) : IsRegularLocalRing (X.Os x) :=
  (f.smoothAt x).isRegularLocalRing

lemma isDomain_os (x : X) : IsDomain (X.Os x) :=
  (f.smoothAt x).isDomain

lemma isIntegral_of_smooth [ConnectedSpace X] : IsIntegral X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isIntegral_of_domain f.isDomain_os

lemma isClopen_component_of_smooth {s : Set X} (hs : s ∈ irreducibleComponents X) :
    IsClopen s :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isClopen_component f.isDomain_os hs

lemma rdim_eq_dim [PreconnectedSpace X] (x : X) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X :=
  have : ConnectedSpace X := ⟨⟨x⟩⟩
  have := f.isIntegral_of_smooth
  (f.smoothAt x).rdim_eq_of_irreducible

end Hom
end Scheme
end AlgebraicGeometry
