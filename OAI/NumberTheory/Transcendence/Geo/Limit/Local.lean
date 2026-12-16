module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Spectral
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Extension.Presentation.Core

/-! # Models and local criteria for spreading

Ad hoc definition `DescendsWith P f`: an fp model exists over a finite
stage, satisfying some property `P`. Comparison with a given descent;
if `P` stable under base-change, it suffices to produce *some* such model.

Applications: open immersions spread; affine morphisms spread;
local criteria for spreading; smooth, étale and closed immersion
properties spread by exhibiting *absolute* fp models on affines
(using Mathlib's results on Noetherian descent of smooth algebras).
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower

universe u
variable {I : Type u} [Preorder I] [OrderTop I] {X S : Tower I}
  {P Q : MorphismProperty Scheme.{u}} {A : Scheme.{u}} {f : A ⟶ S.obj ⊤}

/-- A finite-presentation model with property `P` exists (at all
sufficiently late stages). -/
def DescendsWith (S : Tower I) (P : MorphismProperty Scheme.{u}) (f : A ⟶ S.obj ⊤) : Prop :=
  ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (g : B ⟶ S.obj i) (a : A ⟶ B),
    IsFP g ∧ IsPullback a f g (S.map le_top) ∧ P g

lemma DescendsWith.weaken (h : S.DescendsWith P f)
    (hle : ∀ {i} {B} (g : B ⟶ S.obj i), IsFP g → P g → Q g) :
    S.DescendsWith Q f :=
  h.mono fun _ ⟨_, _, _, hfp, sq, hp⟩ => ⟨_, _, _, hfp, sq, hle _ hfp hp⟩

/-- Extend a cartesian square along a factorization. -/
lemma pullback_step {B C D E : Scheme.{u}} {g : B ⟶ E} {c : C ⟶ D} {d : D ⟶ E}
    {f : A ⟶ C} {a : A ⟶ B} (sq : IsPullback a f g (c ≫ d)) :
    ∃ b, IsPullback b f (pullback.snd g d) c := by
  obtain ⟨b, e, e'⟩ := (IsPullback.of_hasPullback g d).exists_lift a (f ≫ c)
    (by rw [sq.w, Category.assoc])
  exact ⟨b, IsPullback.of_right (by rw [e]; exact sq) e' (IsPullback.of_hasPullback g d)⟩

lemma DescendsWith.iff_after [Stages I] {i : I} (hi : i ≠ ⊤) :
    S.DescendsWith P f ↔ (S.after hi).DescendsWith P f := eventually_after hi

section
variable [P.IsStableUnderBaseChange]

private lemma familyOfSquare [OrderBot I]
    {B : Scheme.{u}} {g : B ⟶ S.obj ⊥} [IsFP g] {a : A ⟶ B}
    (sq : IsPullback a f g (S.map le_top)) (hp : P g) :
    ∃ (X : Tower I) (u : ∀ i, X.obj i ⟶ S.obj i),
      X.Cartesian S u ∧ (∀ i, IsFP (u i)) ∧ (∀ i, P (u i)) ∧ X.obj ⊤ = A ∧ u ⊤ ≍ f := by
  classical
  let Data (i : I) := {p : Σ W : Scheme.{u}, W ⟶ S.obj i //
    ∃ v : p.1 ⟶ B, IsPullback v p.2 g (S.map bot_le)}
  let defaultData (i) : Data i := ⟨⟨_, _⟩, _, IsPullback.of_hasPullback _ _⟩
  let apexData : Data ⊤ := ⟨⟨A, f⟩, a, sq⟩
  let d := Function.update defaultData ⊤ apexData
  choose v hv using fun i => (d i).property
  refine ⟨_, _, (cartesian_const g).ofPullback S.natural_bot hv, ?_, ?_, ?_⟩
  · exact fun i => MorphismProperty.of_isPullback (P := @IsFP) (hv i) inferInstance
  · exact fun i => P.of_isPullback (hv i) hp
  · exact Sigma.mk.inj (congrArg Subtype.val (show d ⊤ = apexData from Function.update_self ..))

/-- Obtain a cartesian family with prescribed generic fiber. -/
lemma DescendsWith.family (h : S.DescendsWith P f) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ (X : Tower (After hi)) (u : ∀ j, X.obj j ⟶ (S.after hi).obj j),
      X.Cartesian (S.after hi) u ∧ (∀ j, IsFP (u j)) ∧ (∀ j, P (u j)) ∧
        X.obj ⊤ = A ∧ u ⊤ ≍ f :=
  h.mono fun _ ⟨_, _, _, _, sq, hp⟩ hi => familyOfSquare (S := S.after hi) sq hp

private lemma iso_of_heq {B C : Scheme.{u}} {u : A ⟶ C} {v : B ⟶ C}
    (h : B = A) (e : v ≍ u) : ∃ i : A ⟶ B, IsIso i ∧ i ≫ v = u := by
  cases h
  cases e
  exact ⟨𝟙 _, inferInstance, Category.id_comp _⟩

lemma Cartesian.spread_of_model [Stages I] [X.Good] [S.Good]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i)) (h : S.DescendsWith P (g ⊤)) :
    ∀ᶠ i in stages I, P (g i) := by
  obtain ⟨i, hi, hi'⟩ := h.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, e, e'⟩ := hi' hi
  obtain ⟨b, hb, hb'⟩ := iso_of_heq e e'
  have := hu.good hfp
  rw [eventually_after hi]
  filter_upwards [hu.descends_with (fun _ => inferInstance) (hg.after hi) (fun _ => hl _)
    b hb' (@IsIso Scheme _) hb]
  rintro j ⟨a, eq, -, ha⟩
  have sq : IsPullback a (g j.val) (u j) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [eq, Category.comp_id]⟩
  exact P.of_isPullback sq (hp j)

lemma Cartesian.spread_factorization [Stages I] [X.Good] [S.Good] [Spreads Q]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i))
    (hf : S.DescendsWith P f) {a : X.obj ⊤ ⟶ A} (ha : Q a) (he : a ≫ f = g ⊤) :
    ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (u : B ⟶ S.obj i) (b : X.obj i ⟶ B)
      (c : A ⟶ B), b ≫ u = g i ∧ IsFP u ∧ P u ∧ Q b ∧
      IsPullback c f u (S.map le_top) ∧ IsPullback (X.map le_top) a b c := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, rfl, e⟩ := hi' hi
  cases e
  have := hu.good hfp
  exact (eventually_after hi).mpr ((hu.descends_with (fun _ => inferInstance) (hg.after hi)
    (fun _ => hl _) a he Q ha).mono fun j ⟨b, eq, sq, hb⟩ =>
      ⟨_, _, _, _, eq, hfp _, hp _, hb, hu le_top, sq⟩)

end

/-! ## Open immersions -/

variable [Stages I] [S.Good]

lemma descendsWith_open [CompactSpace A] (f : A ⟶ S.obj ⊤) [IsOpenImmersion f] :
    S.DescendsWith @IsOpenImmersion f := by
  refine (S.descends_open f.opensRange (isCompact_range f.continuous)).mono ?_
  rintro i ⟨U, hU, he⟩
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have hs : Set.range (f ≫ S.map le_top) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change f x ∈ S.map le_top ⁻¹ᵁ U
    rw [he]
    exact ⟨x, rfl⟩
  refine ⟨_, U.ι, IsOpenImmersion.lift _ _ hs, .mk, ?_, inferInstance⟩
  exact IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac ..).symm
    ((congrArg _ U.opensRange_ι).trans he)

instance : Spreads @IsOpenImmersion where
  eventually hf hl _ := hf.spread_of_model hl (descendsWith_open _)

/-! ## Restriction to opens -/

/-! ## Local criteria -/

/-! ## Fixed models -/

lemma descends_abs {B : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from B)]
    (b : S.obj ⊤ ⟶ B) :
    ∀ᶠ i in stages I, ∃ c : S.obj i ⟶ B, S.map le_top ≫ c = b :=
  let ⟨_, hi⟩ := exists_stage I
  (S.descends_map hi (terminal.from B) (terminal.from _) b (terminal.hom_ext ..)).mono
    fun _ ⟨_, _, hc, _⟩ => ⟨_, hc⟩

lemma DescendsWith.of_fixed [P.IsStableUnderBaseChange]
    {B C : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from C)] {g : B ⟶ C}
    [IsFP g] {a : A ⟶ B} {b : S.obj ⊤ ⟶ C} (sq : IsPullback a f g b) (hp : P g) :
    S.DescendsWith P f := by
  refine (descends_abs b).mono ?_
  rintro i ⟨c, rfl⟩
  obtain ⟨_, hs⟩ := pullback_step sq
  exact ⟨_, _, _, inferInstance, hs, P.pullback_snd _ _ hp⟩

lemma isFP_spec_finiteType (R : Type u) [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R] :
    IsFP (terminal.from (Spec (.of R))) := by
  let g := (algebraMap ℤ R).comp ULift.ringEquiv.{0, u}.toRingHom
  have hg : g.FinitePresentation :=
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)).comp
        (.of_bijective ULift.ringEquiv.bijective)
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom g)) :=
    HasRingHomProperty.Spec_iff.mpr hg
  let hiso := specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal
  rw [terminal.hom_ext (terminal.from _) (Spec.map (CommRingCat.ofHom g) ≫ hiso.hom)]
  exact .mk

/-- Property of admitting a model over an absolute fp base. -/
def fixedModel (P : MorphismProperty Scheme.{u}) : MorphismProperty Scheme.{u} :=
  fun _ _ f => ∃ (B C : Scheme.{u}) (g : B ⟶ C) (a : _ ⟶ B) (b : _ ⟶ C),
    IsPullback a f g b ∧ IsFP g ∧ IsFP (terminal.from C) ∧ P g

lemma fixedModel_descendsWith [P.IsStableUnderBaseChange] (h : fixedModel P f) :
    S.DescendsWith P f := by
  obtain ⟨_, _, _, _, _, sq, _, _, hp⟩ := h
  exact .of_fixed sq hp

instance : (fixedModel P).IsStableUnderBaseChange where
  of_isPullback := by
    rintro _ _ _ _ _ _ _ _ sq ⟨_, _, _, _, _, hs, h⟩
    exact ⟨_, _, _, _, _, sq.paste_horiz hs, h⟩

open scoped TensorProduct
local notation "sp[" R "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap R B))

lemma fixedModel_tensor {R B R₀ B₀ : Type u} [CommRing R] [CommRing B] [CommRing R₀]
    [CommRing B₀] [Algebra R B] [Algebra R₀ B₀] [Algebra R₀ R] [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀]
    [Algebra.FinitePresentation R₀ B₀] (e : R ⊗[R₀] B₀ ≃ₐ[R] B)
    (hp : P sp[R₀, B₀]) : fixedModel P sp[R, B] := by
  have : LocallyOfFinitePresentation sp[R₀, B₀] :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let g := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have sq : IsPullback (g ≫ (pullbackSpecIso R₀ R B₀).inv) sp[R, B]
      (pullback.fst _ _) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    constructor
    dsimp only [g]
    rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp, Category.comp_id]
    congr 1
    ext r
    exact e.commutes r
  exact ⟨_, _, _, _, _, sq.paste_horiz (.flip (.of_hasPullback _ _)), .mk, isFP_spec_finiteType _, hp⟩

lemma fixedModel_affine [P.IsStableUnderBaseChange]
    (h : ∀ (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
      [Algebra.FinitePresentation R B], P sp[R, B] → fixedModel P sp[R, B])
    {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] (hp : P g) : fixedModel P g := by
  let := g.appTop.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(A, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp (inferInstance : LocallyOfFinitePresentation g)
  have sq : IsPullback A.isoSpec.hom g (Spec.map g.appTop) Y.isoSpec.hom :=
    .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩
  have sq' : IsPullback A.isoSpec.inv (Spec.map g.appTop) g Y.isoSpec.inv :=
    .of_horiz_isIso ⟨by rw [Iso.inv_comp_eq, ← Category.assoc, sq.w, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  exact (fixedModel P).of_isPullback sq
    (h Γ(Y, ⊤) Γ(A, ⊤) (P.of_isPullback sq' hp))

lemma fixedModel_top_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] : fixedModel ⊤ g := by
  refine fixedModel_affine ?_ g trivial
  intro R B _ _ _ _ _
  let p := Algebra.Presentation.ofFinitePresentation R B
  exact fixedModel_tensor (p.tensorModelOfHasCoeffsEquiv p.Core) trivial

end OAI.NumberTheory.Transcendence.Spread.Tower
