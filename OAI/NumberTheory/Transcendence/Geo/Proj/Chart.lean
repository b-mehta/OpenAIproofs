module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.AffineSpace

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Proj.AppLE

/-!
# Universal property of affine opens

`IsAffineOpen.exists_appLE`, `IsAffineOpen.appLE_hom_ext`: if `U` is an
affine open of `Y`, a morphism `f : X ⟶ Y` landing in `U` is equivalent
to a morphism `Γ(Y, U) ⟶ Γ(X, ⊤)`, by `f.appLE`.
-/

public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace Scheme.Hom

lemma appLE_top (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_rfl = f.appTop :=
  f.appLE_eq_app

@[reassoc]
lemma appLE_appTop (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ h ≫ f.appTop = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) := by
  erw [← appLE_top, appLE_comp_appLE]

lemma appLE_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appTop (g.appLE U ⊤ h s) = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) s :=
  ConcreteCategory.congr_hom (appLE_appTop f g U h) s

lemma appLE_congr_hom {f g : X ⟶ Y} (e : f = g) {U V} (hf : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V (e ▸ hf) := by cases e; rfl

end Scheme.Hom

lemma Scheme.Opens.topIso_inv_eq_appLE (U : Y.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  rw [U.ι_appLE, topIso_inv]
  rfl

namespace Scheme.Opens

/-- Lift a map landing in `U`. -/
def liftHom (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) : X ⟶ U :=
  IsOpenImmersion.lift U.ι f (by rw [U.range_ι]; rintro _ ⟨x, rfl⟩; exact hf trivial)

@[reassoc (attr := simp)]
lemma liftHom_ι (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.liftHom f hf ≫ U.ι = f :=
  IsOpenImmersion.lift_fac ..

@[reassoc]
lemma topIso_inv_liftHom_appTop (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.topIso.inv ≫ (U.liftHom f hf).appTop = f.appLE U ⊤ hf := by
  rw [topIso_inv_eq_appLE, Hom.appLE_appTop]
  exact Hom.appLE_congr_hom (U.liftHom_ι ..) _

lemma topIso_inv_liftHom_appTop_apply (U : Y.Opens) (f : X ⟶ Y)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (U.liftHom f hf).appTop (U.topIso.inv s) = f.appLE U ⊤ hf s :=
  ConcreteCategory.congr_hom (U.topIso_inv_liftHom_appTop f hf) s

end Scheme.Opens

namespace IsAffineOpen

open Scheme

variable {U : Y.Opens}

theorem appLE_hom_ext (hU : IsAffineOpen U) {f g : X ⟶ Y}
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U)
    (h : f.appLE U ⊤ hf = g.appLE U ⊤ hg) : f = g := by
  rw [← U.liftHom_ι _ hf, ← U.liftHom_ι _ hg]
  have : IsAffine U := hU
  congr 1
  apply ext_of_isAffine
  rwa [← cancel_epi U.topIso.inv, U.topIso_inv_liftHom_appTop,
    U.topIso_inv_liftHom_appTop]

theorem exists_appLE (hU : IsAffineOpen U) (φ : Γ(Y, U) ⟶ Γ(X, ⊤)) :
    ∃ f : X ⟶ Y, ∃ hf : ⊤ ≤ f ⁻¹ᵁ U, f.appLE U ⊤ hf = φ := by
  let g := X.toSpecΓ ≫ Spec.map φ ≫ hU.isoSpec.inv
  refine ⟨g ≫ U.ι, fun x _ ↦ (g x).2, ?_⟩
  rw [← Hom.appLE_appTop _ _ _ U.ι_preimage_self.ge, ← U.topIso_inv_eq_appLE]
  dsimp only [g]
  rw [Hom.comp_appTop, Hom.comp_appTop, hU.isoSpec_inv_appTop, toSpecΓ_appTop]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ΓSpecIso_naturality]

end IsAffineOpen

end AlgebraicGeometry
end
end

end

/-!
# Canonical affine charts on projective space

* `PSpace.chart`: standard affine open
* `PSpace.ratio i j`: the section `xⱼ/xᵢ` on the i-th standard open
* the sections generate freely as a ℤ-algebra (omitting j = i)
* cocycle identities
* `PSpace.exists_hom_chart`, `PSpace.hom_ext_chart`: universal property of the chart
* `PSpace.relChart`, `PSpace.relRatio`: charts and ratios on the relative
  projective space `S × PSpace ι`.
* `PSpace.relChartIso`: identification with affine space
-/

public section

open CategoryTheory
noncomputable section

namespace AlgebraicGeometry.PSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial HomogeneousLocalization

variable {ι : Type}
local notation "A" => MvPolynomial ι ℤ
local notation "𝒜" => homogeneousSubmodule ι ℤ

theorem x_mem (i : ι) : X i ∈ 𝒜 1 := isHomogeneous_X _ _

/-- Scaling formula for homogeneous polynomials, in the form convenient
for comparing two evaluations. -/
theorem hom_eval_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    (f g : MvPolynomial σ R →+* S)
    (t : S) (hC : ∀ r, f (C r) = g (C r))
    (hX : ∀ i, f (X i) = t * g (X i)) :
    f p = t ^ d * g p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [monomial_eq, map_mul, map_mul, hC]
  simp only [Finsupp.prod, map_prod, map_pow, hX, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hp (mem_support_iff.mp he)]
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  rw [mul_left_comm]

section
variable (i j : ι)

@[expose] def frac (i j : ι) : Away 𝒜 (X i) :=
  HomogeneousLocalization.mk ⟨1, ⟨X j, x_mem j⟩, ⟨X i, x_mem i⟩, Submonoid.mem_powers _⟩

private lemma val_frac : (frac i j).val =
    IsLocalization.mk' _ (X j) (⟨X i, Submonoid.mem_powers _⟩ :
      Submonoid.powers (X i : A)) := by
  rw [frac, val_mk, Localization.mk_eq_mk']

private lemma frac_self : frac i i = 1 := by
  apply val_injective
  rw [val_frac, val_one]
  exact IsLocalization.mk'_self _ _

local notation "B" => MvPolynomial {j : ι // j ≠ i} ℤ

@[expose] def into : B →+* Away 𝒜 (X i) :=
  eval₂Hom (Int.castRingHom _) (fun j ↦ frac i j)

lemma into_X (j : {j : ι // j ≠ i}) :
    into i (X j) = frac i j :=
  eval₂_X _ _ _

theorem bijective_into : Function.Bijective (into i) := by
  classical
  let f : A →+* B := eval₂Hom (Int.castRingHom _)
    (fun j ↦ if h : j = i then 1 else X ⟨j, h⟩)
  have fi : f (X i) = 1 := by simp [f]
  have fj (j : {j : ι // j ≠ i}) : f (X j.val) = X j := by simp [f, j.property]
  let D := Away 𝒜 (X i)
  let L := Localization (Submonoid.powers (X i : A))
  have hf : IsUnit (f (X i)) := fi.symm ▸ isUnit_one
  refine ⟨?_, fun z => ?_⟩
  · let g : D →+* B := (IsLocalization.Away.lift _ hf).comp (algebraMap D L)
    refine Function.LeftInverse.injective (f := into i) (g := g) (RingHom.congr_fun
      (ringHom_ext' (RingHom.ext_int _ _) fun j => ?_ : g.comp (into i) = RingHom.id B))
    change IsLocalization.Away.lift _ hf ((into i (X j)).val) = X j
    rw [into_X, val_frac, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    change _ = f (X i) * _
    rw [fj, fi, one_mul]
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective 𝒜 (x_mem i) z
  refine ⟨f p, (val_injective _ ?_).symm⟩
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  let g := (algebraMap D L).comp ((into i).comp f)
  change algebraMap A L p = g p * algebraMap A L (X i ^ n)
  rw [map_pow, mul_comm]
  have hp' : p.IsHomogeneous n := by rwa [smul_eq_mul, mul_one] at hp
  refine hom_eval_scale hp' _ _ _
    (RingHom.congr_fun (RingHom.ext_int ((algebraMap A L).comp C) (g.comp C))) fun k => ?_
  change _ = _ * (into i (f (X k))).val
  by_cases h : k = i
  · rw [h, fi, map_one, val_one, mul_one]
  rw [fj ⟨k, h⟩, into_X, val_frac, mul_comm, IsLocalization.mk'_spec]

end

-- For transporting along PSpace.eq_proj.
structure Atlas (σ : Type) (S : Scheme.{0}) where
  U : σ → S.Opens
  r : (i : σ) → σ → Γ(S, U i)
  iso : ∀ i : σ, MvPolynomial { j : σ // j ≠ i } ℤ ≃+* Γ(S, U i)
  cover : ⨆ i, U i = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  r_self : ∀ i, r i i = 1
  iso_X : ∀ i j, iso i (X j) = r i j
  unit : ∀ i j x (hi : x ∈ U i), IsUnit (S.presheaf.germ _ x hi (r i j)) ↔ x ∈ U j
  cocycle : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j),
    (S.presheaf.germ _ x hi (r i j)) * (S.presheaf.germ _ x hj (r j k))
      = S.presheaf.germ _ x hi (r i k)

@[expose] def sec (i j : ι) : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (X i)) :=
  Proj.awayToSection 𝒜 _ (frac i j)

theorem cover :
    ⨆ i, Proj.basicOpen 𝒜 (X i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨_, x_mem i⟩) ?_
  refine top_le_iff.mp ?_
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [← Int.cast_id (n := n), map_intCast]
    exact intCast_mem _ _
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

local instance (x : ProjectiveSpectrum 𝒜) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime

private def φ (x : ProjectiveSpectrum 𝒜) :
    ((Proj 𝒜).presheaf.stalk x) ≃+* AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal :=
  Proj.stalkIso' 𝒜 x

private theorem val_germ_sec (i j : ι) (x : ProjectiveSpectrum 𝒜)
    (h : x ∈ Proj.basicOpen 𝒜 (X i)) :
    (φ x ((Proj 𝒜).presheaf.germ _ x h (sec i j))).val =
      IsLocalization.mk' _ (X j) (⟨X i, h⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
  refine Eq.trans (congrArg val (Proj.stalkIso'_germ 𝒜 _ x h (sec i j))) ?_
  refine Eq.trans (ProjectiveSpectrum.Proj.awayToSection_apply _ (X i) (frac i j) ⟨x, h⟩) ?_
  rw [val_frac, IsLocalization.map_mk']
  rfl

theorem germ_sec_unit (i j : ι) (x : ProjectiveSpectrum 𝒜)
    (h : x ∈ Proj.basicOpen 𝒜 (X i)) :
    IsUnit ((Proj 𝒜).presheaf.germ _ x h (sec i j)) ↔ x ∈ Proj.basicOpen 𝒜 (X j) := by
  rw [← isUnit_map_iff (φ x), ← isUnit_iff_isUnit_val,
    val_germ_sec, IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

@[expose] def projAtlas : Atlas ι (Proj 𝒜) where
  U i := Proj.basicOpen 𝒜 (X i)
  r := sec
  iso i := (RingEquiv.ofBijective (into i) (bijective_into i)).trans
    ((Proj.basicOpenIsoAway 𝒜 (X i) (x_mem i) Nat.one_pos).commRingCatIsoToRingEquiv)
  cover := cover
  affine i := Proj.isAffineOpen_basicOpen 𝒜 (X i) (x_mem i) Nat.one_pos
  r_self i := by rw [sec, frac_self, map_one]
  iso_X i j := congrArg (fun z ↦ Proj.awayToSection 𝒜 (X i) z) (into_X i j)
  unit := germ_sec_unit
  cocycle i j k x hi hj := by
    apply (φ x).injective
    apply val_injective
    erw [map_mul, val_mul, val_germ_sec, val_germ_sec, val_germ_sec,
        ← IsLocalization.mk'_mul, mul_comm (X j), IsLocalization.mk'_mul,
        IsLocalization.mk'_self, mul_one]

@[expose] def atlas : Atlas ι (PSpace ι) :=
  (eq_proj ι).symm ▸ projAtlas

/-- Standard open subset of projective space. -/
def chart (i : ι) : (PSpace ι).Opens :=
  atlas.U i

/-- Standard ratio section `xⱼ/xᵢ` on `chart i`. -/
def ratio (i j : ι) : Γ(PSpace ι, chart i) :=
  atlas.r i j

/-- The sections of projective space on `chart i` form a polynomial ring. -/
def chartEquiv (i : ι) :
    MvPolynomial { j : ι // j ≠ i } ℤ ≃+* Γ(PSpace ι, chart i) :=
  atlas.iso i

variable (i j : ι)

theorem iSup_chart : ⨆ i : ι, chart i = ⊤ := atlas.cover

theorem exists_mem_chart (x : PSpace ι) : ∃ i, x ∈ chart i :=
  TopologicalSpace.Opens.mem_iSup.mp (by rw [iSup_chart]; exact trivial)

theorem isAffineOpen_chart : IsAffineOpen (chart i) := atlas.affine i

@[simp]
theorem ratio_self : ratio i i = 1 := atlas.r_self i

@[simp]
theorem chartEquiv_X (k : { j : ι // j ≠ i }) :
    chartEquiv i (X k) = ratio i k := atlas.iso_X i k

theorem isUnit_germ_ratio (x : PSpace ι) (hi : x ∈ chart i) :
    IsUnit ((PSpace ι).presheaf.germ _ x hi (ratio i j)) ↔ x ∈ chart j :=
  atlas.unit i j x hi

theorem germ_ratio_mul (k : ι) (x : PSpace ι) (hi : x ∈ chart i) (hj : x ∈ chart j) :
    (PSpace ι).presheaf.germ _ x hi (ratio i j) *
      (PSpace ι).presheaf.germ _ x hj (ratio j k)
    = (PSpace ι).presheaf.germ _ x hi (ratio i k) :=
  atlas.cocycle i j k x hi hj

/-- Identification with the standard open and ratio on `Proj ℤ[xᵢ]`, made
precise as equality of triples (scheme, open, section). -/
theorem chart_ratio_eq_proj :
    (⟨PSpace ι, chart i, ratio i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U)) =
    ⟨Proj 𝒜, Proj.basicOpen 𝒜 (X i), Proj.awayToSection 𝒜 _
      (HomogeneousLocalization.mk ⟨1, ⟨X j, isHomogeneous_X _ _⟩,
        ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩ := by
  let t (S) (a : Atlas ι S) :=
    (⟨S, a.U i, a.r i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U))
  suffices ∀ (S : Scheme.{0}) (h : Proj 𝒜 = S),
      t S (h ▸ projAtlas) = t _ projAtlas from this _ (eq_proj ι).symm
  rintro _ rfl
  rfl

end AlgebraicGeometry.PSpace

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)
local notation "Idx" => { j : ι // j ≠ i }

theorem hom_ext_chart {f g : T ⟶ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ chart i) (hg : ⊤ ≤ g ⁻¹ᵁ chart i)
    (h : ∀ j, j ≠ i → f.appLE _ ⊤ hf (ratio i j) = g.appLE _ ⊤ hg (ratio i j)) :
    f = g := by
  apply (isAffineOpen_chart i).appLE_hom_ext hf hg
  rw [← cancel_epi (chartEquiv i).toCommRingCatIso.hom]
  ext : 1
  apply ringHom_ext'
  · exact RingHom.ext_int _ _
  intro j
  change f.appLE _ _ _ (chartEquiv i (X j)) = g.appLE _ _ _ (chartEquiv i (X j))
  rw [chartEquiv_X]
  exact h _ j.2

theorem exists_hom_chart (v : Idx → Γ(T, ⊤)) :
    ∃ f : T ⟶ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ chart i,
    ∀ j : Idx, f.appLE _ ⊤ hf (ratio i j) = v j := by
  obtain ⟨f, hf, h⟩ := (isAffineOpen_chart i).exists_appLE
    ((chartEquiv i).toCommRingCatIso.inv ≫
      CommRingCat.ofHom (eval₂Hom (Int.castRingHom _) v))
  refine ⟨f, hf, fun j ↦ ?_⟩
  rw [h, ← chartEquiv_X]
  change eval₂ _ _ ((chartEquiv i).symm (chartEquiv i _)) = _
  rw [RingEquiv.symm_apply_apply, eval₂_X]

section Relative
variable (S)

/-- Relative chart. -/
abbrev relChart : (S ⨯ PSpace ι).Opens :=
  (prod.snd : S ⨯ PSpace ι ⟶ _) ⁻¹ᵁ chart i

/-- Ratio section on the relative chart. -/
@[expose]
def relRatio (j : ι) : Γ(S ⨯ PSpace ι, relChart S i) :=
  (prod.snd : S ⨯ _ ⟶ _).app _ (ratio i j)

theorem exists_mem_relChart (x : ↥(S ⨯ PSpace ι)) : ∃ i, x ∈ relChart S i :=
  exists_mem_chart ((prod.snd : S ⨯ PSpace ι ⟶ _) x)

variable {S}

theorem appLE_relRatio (f : T ⟶ S ⨯ PSpace ι) (U : T.Opens)
    (hf : U ≤ f ⁻¹ᵁ relChart S i) (j : ι) :
    f.appLE _ _ hf (relRatio S i j) =
      (f ≫ prod.snd).appLE (chart i) U hf (ratio i j) := by
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appLE f prod.snd (chart i) U hf) (ratio i j)).symm

theorem hom_ext_relChart {f g : T ⟶ S ⨯ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ relChart S i) (hg : ⊤ ≤ g ⁻¹ᵁ relChart S i)
    (h₁ : f ≫ prod.fst = g ≫ prod.fst)
    (h₂ : ∀ j, j ≠ i → f.appLE _ ⊤ hf (relRatio S i j) =
        g.appLE _ ⊤ hg (relRatio S i j)) :
    f = g := by
  refine prod.hom_ext h₁ (hom_ext_chart i hf hg ?_)
  simp only [appLE_relRatio] at h₂
  exact h₂

theorem exists_hom_relChart (g : T ⟶ S) (v : Idx → Γ(T, ⊤)) :
    ∃ f : T ⟶ S ⨯ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ relChart S i,
    f ≫ prod.fst = g ∧
    ∀ j : Idx, f.appLE _ _ hf (relRatio S i j) = v j := by
  obtain ⟨h, hh, hv⟩ := exists_hom_chart i v
  have hf : ⊤ ≤ prod.lift g h ⁻¹ᵁ relChart S i := by
    change ⊤ ≤ (prod.lift g h ≫ prod.snd) ⁻¹ᵁ chart i
    rwa [prod.lift_snd]
  refine ⟨_, hf, prod.lift_fst _ _, fun j ↦ ?_⟩
  erw [appLE_relRatio, Scheme.Hom.appLE_congr_hom (prod.lift_snd ..)]
  exact hv j

variable (S)

local notation "U" => relChart S i
local notation "p" => 𝔸(Idx; S) ↘ S

private def relChartMap : (U).toScheme ⟶ 𝔸(Idx; S) :=
  AffineSpace.homOfVector ((U).ι ≫ prod.fst)
    (fun j ↦ (U).topIso.inv (relRatio S i j))

private lemma relChartMap_over :
    relChartMap S i ≫ p = (U).ι ≫ prod.fst :=
  AffineSpace.homOfVector_over ..

private lemma relChartMap_coord (j : Idx) :
    (relChartMap S i).appTop (AffineSpace.coord S j) =
      (U).topIso.inv (relRatio S i j) :=
  AffineSpace.homOfVector_appTop_coord ..

private lemma relChartMap_iso : IsIso (relChartMap S i) := by
  refine isIso_of_yoneda_map_bijective _ fun Z ↦ ⟨?_, ?_⟩
  · intro f g h
    change f ≫ relChartMap S i = g ≫ relChartMap S i at h
    have hm (a : Z ⟶ U) : ⊤ ≤ (a ≫ (U).ι) ⁻¹ᵁ U :=
      fun x _ ↦ (a x).2
    rw [← cancel_mono (U).ι]
    apply hom_ext_relChart i (hm f) (hm g)
    · rw [Category.assoc, Category.assoc, ← relChartMap_over, ← Category.assoc,
        ← Category.assoc, h]
    · intro j hj
      have hz := congrArg (fun a ↦ Scheme.Hom.appTop a
        (AffineSpace.coord S (⟨j, hj⟩ : Idx))) h
      dsimp only at hz
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, CommRingCat.comp_apply, relChartMap_coord,
        (U).topIso_inv_eq_appLE, Scheme.Hom.appLE_appTop_apply,
        Scheme.Hom.appLE_appTop_apply] at hz
      exact hz
  · intro f
    obtain ⟨g, hg, h₁, h₂⟩ := exists_hom_relChart i (f ≫ p)
      (fun j ↦ f.appTop (AffineSpace.coord S j))
    refine ⟨(U).liftHom g hg, AffineSpace.hom_ext ?_ ?_⟩
    · rw [Category.assoc, relChartMap_over, (U).liftHom_ι_assoc, h₁]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, relChartMap_coord,
        (U).topIso_inv_liftHom_appTop_apply, h₂ j]

/-- Identification of the relative chart with affine space. -/
def relChartIso : (U).toScheme ≅ 𝔸(Idx; S) :=
  have := relChartMap_iso S i
  asIso (relChartMap S i)

@[reassoc]
theorem relChartIso_hom_over :
    (relChartIso S i).hom ≫ p = (U).ι ≫ prod.fst :=
  relChartMap_over S i

theorem relChartIso_hom_coord (j : Idx) :
    (relChartIso S i).hom.appTop (AffineSpace.coord S j) =
      (U).topIso.inv (relRatio S i j) :=
  relChartMap_coord S i j

/-- Inclusion of affine space in relative projective space. -/
@[expose] def ofAffine : 𝔸(Idx; S) ⟶ S ⨯ PSpace ι :=
  (relChartIso S i).inv ≫ (U).ι

instance : IsOpenImmersion (ofAffine S i) := by unfold ofAffine; infer_instance

@[reassoc (attr := simp)]
theorem ofAffine_fst : ofAffine S i ≫ prod.fst = p := by
  rw [ofAffine, Category.assoc, ← relChartIso_hom_over, Iso.inv_hom_id_assoc]

@[simp] theorem opensRange_ofAffine : (ofAffine S i).opensRange = U := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (U).opensRange_ι

theorem preimage_ofAffine : ofAffine S i ⁻¹ᵁ U = ⊤ :=
  top_le_iff.mp fun x _ ↦ ((relChartIso S i).inv x).2

theorem ofAffine_ratio (j : Idx) :
    (ofAffine S i).appLE _ ⊤ (preimage_ofAffine S i).ge (relRatio S i j) =
      AffineSpace.coord S j := by
  unfold ofAffine
  rw [← Scheme.Hom.appLE_appTop _ _ _ (U).ι_preimage_self.ge, CommRingCat.comp_apply,
      ← (U).topIso_inv_eq_appLE, ← relChartIso_hom_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

theorem isAffineOpen_relChart [IsAffine S] : IsAffineOpen U :=
  IsAffine.of_isIso (relChartIso S i).hom

end Relative

end AlgebraicGeometry.PSpace
