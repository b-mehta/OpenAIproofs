module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxSh
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Extension.Presentation.Core
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValPair

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Limit.Formal

/-!
# Formal spreading arguments

Consequences of spreading morphisms and equalities, notably:
* descend a factorization with properties
* isomorphisms spread
* diagonal criterion for spreading (monos, separated, formally unramified)
* projective spreads, given closed immersions; quasi-projective, given immersions
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {X Y Z : Tower I} [X.Good] [Y.Good]

lemma Cartesian.descends_with
    {f : ∀ i, Y.obj i ⟶ Z.obj i} (hf : Y.Cartesian Z f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i))
    {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (ha' : ∀ i, LocallyOfFinitePresentation (a i))
    (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (hp : P b) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ IsPullback (X.map le_top) b g (Y.map le_top) ∧ P g := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' ha.natural b h).exists_stage
  obtain ⟨g,hg,he,rfl⟩ := hi' hi
  have hc := hg.cartesian_of_comp_eq (hf.after hi) (ha.after hi) he
  have hg' (j) : LocallyOfFinitePresentation (g j) := by
    have : LocallyOfFinitePresentation (g j ≫ f j.val) := by rw [he]; exact ha' _
    exact AlgebraicGeometry.LocallyOfFinitePresentation.of_comp (g j) (f j.val)
  exact (eventually_after hi).mpr ((hc.spread P hg' hp).mono
    fun j hj => ⟨g j,he j,hc le_top,hj⟩)

lemma Cartesian.eventually_isIso
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i)) (h : IsIso (f ⊤)) :
    ∀ᶠ i in stages I, IsIso (f i) := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' (cartesian_id Y).natural (inv _)
    (IsIso.inv_hom_id _)).exists_stage
  obtain ⟨g,hg,he,ht⟩ := hi' hi
  refine (eventually_after hi).mpr (((hf.after hi).eventually_eq ?_
    ((hf.after hi).natural.comp hg) (cartesian_id _).natural ?_ ?_).mono
      fun j hj => ⟨g j, hj, he j⟩)
  · exact fun _ => inferInstance
  · intro j
    rw [Category.assoc, he, Category.id_comp]
    exact Category.comp_id (f j.val)
  · rw [ht]
    exact IsIso.hom_inv_id _

end Tower

instance : Spreads (@IsIso Scheme.{u} _) where
  eventually := Tower.Cartesian.eventually_isIso

instance : Spreads (MorphismProperty.isomorphisms Scheme.{u}) :=
  inferInstanceAs (Spreads (@IsIso Scheme.{u} _))

end OAI.NumberTheory.Transcendence.Spread
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Limit.Spectral

/-!
# Points and topology of approximation towers

A good tower is a limit of spectral spaces, hence we can test patch
emptiness on the limit. As an application we show that a jointly
surjective family of fp morphisms spreads to a jointly surjective
family at a finite stage.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u

variable {I : Type u} [Preorder I] [OrderTop I] (X : Tower I)


variable [Stages I] [X.Good]

open Topology

variable {X}

/-! ## Opens -/

variable (X)

lemma descends_open (U : (X.obj ⊤).Opens) (h : IsCompact (U : Set (X.obj ⊤))) :
    ∀ᶠ i in stages I, ∃ V : (X.obj i).Opens, IsCompact (V : Set (X.obj i)) ∧
      X.map le_top ⁻¹ᵁ V = U := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,V,hV,e⟩ := exists_preimage_eq X.diagram X.cone X.isLimit U h
  exact (eventually_ge_stages i.unop.property).mono fun _ g =>
    ⟨X.map g ⁻¹ᵁ V, QuasiCompact.isCompact_preimage (f := X.map g) _ V.isOpen hV,
      by rw [← Scheme.Hom.comp_preimage, map_comp]; exact e⟩

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Limit.Local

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
end
end

end

/-! # Descent of finitely presented schemes by binary gluing

We record the basic facts on gluing two schemes along an open
subscheme, using Mathlib's gluing theory. Then if `X = Y ∪ Z`
over the apex is fp as are its two opens, and both opens descend to
a finite stage, so does `X`: descend the common open and glue.

This yields descent of every fp scheme, by induction on the size
of an affine cover.
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

variable {U X Y Z W : Scheme.{u}}

/-- `Z` is covered by two opens with intersection `U`. -/
structure OpenPair (a : U ⟶ X) (b : U ⟶ Y) (j : X ⟶ Z) (k : Y ⟶ Z) : Prop where
  sq : IsPullback a b j k
  left : IsOpenImmersion j
  right : IsOpenImmersion k
  covers (z : Z) : z ∈ Set.range j ∨ z ∈ Set.range k

namespace OpenPair
variable {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)
include h

lemma flip : OpenPair b a k j :=
  ⟨h.sq.flip, h.right, h.left, fun z => (h.covers z).symm⟩

lemma open_a : IsOpenImmersion a :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.sq.flip h.right

@[implicit_reducible] def cover : Z.OpenCover where
  I₀ := Bool
  X := Bool.rec X Y
  f := Bool.rec j k
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => (h.covers z).elim (fun hz => ⟨false, hz⟩) (fun hz => ⟨true, hz⟩), ?_⟩
    exact Bool.rec h.left h.right

private lemma compatible {f : X ⟶ W} {g : Y ⟶ W} (e : a ≫ f = b ≫ g) :
    pullback.fst j k ≫ f = pullback.snd j k ≫ g := by
  obtain ⟨m, hm, hm'⟩ := h.sq.exists_lift _ _ (pullback.condition (f := j) (g := k))
  rw [← hm, ← hm', Category.assoc, Category.assoc, e]

omit h in
private lemma compatible_self (j : X ⟶ Z) (hj : IsOpenImmersion j) (f : X ⟶ W) :
    pullback.fst j j ≫ f = pullback.snd j j ≫ f :=
  congrArg (· ≫ f) ((cancel_mono j).mp pullback.condition)

lemma pushout : IsPushout a b j k := by
  refine .mk' h.sq.w (fun _ _ _ e e' => h.cover.hom_ext _ _ (Bool.rec e e')) ?_
  intro T f g e
  let u : ∀ i, h.cover.X i ⟶ T := Bool.rec f g
  have hu (i i') : pullback.fst (h.cover.f i) (h.cover.f i') ≫ u i =
      pullback.snd _ _ ≫ u i' := by
    cases i <;> cases i'
    · exact compatible_self _ h.left f
    · exact h.compatible e
    · exact h.flip.compatible e.symm
    · exact compatible_self _ h.right g
  exact ⟨_, h.cover.ι_glueMorphisms u hu false, h.cover.ι_glueMorphisms u hu true⟩

lemma qc_left [QuasiCompact b] : QuasiCompact j := by
  have := h.left
  let : IsZariskiLocalAtTarget (@QuasiCompact.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  apply IsZariskiLocalAtTarget.of_openCover (P := @QuasiCompact) h.cover
  intro i; cases i
  · change QuasiCompact (pullback.snd j j)
    infer_instance
  · change QuasiCompact (pullback.snd j k)
    rw [← h.sq.isoPullback_inv_snd]
    infer_instance

lemma isCompact {s : Set Z} (hj : IsCompact (j ⁻¹' s)) (hk : IsCompact (k ⁻¹' s)) :
    IsCompact s := by
  have hu : Set.range j ∪ Set.range k = Set.univ := Set.eq_univ_of_forall h.covers
  have hv := (hj.image j.continuous).union (hk.image k.continuous)
  rwa [Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range,
    ← Set.inter_union_distrib_left, hu, Set.inter_univ] at hv

lemma compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace Z :=
  ⟨h.isCompact isCompact_univ isCompact_univ⟩

lemma quasiSeparatedSpace [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    [QuasiCompact a] [QuasiCompact b] : QuasiSeparatedSpace Z := by
  have := h.qc_left
  have := h.flip.qc_left
  refine ⟨fun A B ha hca hb hcb => ?_⟩
  have H {T : Scheme.{u}} [QuasiSeparatedSpace T] (u : T ⟶ Z) [QuasiCompact u] :
      IsCompact (u ⁻¹' (A ∩ B)) :=
    (QuasiCompact.isCompact_preimage _ ha hca).inter_of_isOpen
      (QuasiCompact.isCompact_preimage _ hb hcb) (ha.preimage u.continuous) (hb.preimage u.continuous)
  exact h.isCompact (H j) (H k)

lemma isFP [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace U]
    (f : Z ⟶ W) (hj : IsFP (j ≫ f)) (hk : IsFP (k ≫ f)) : IsFP f := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace (j ≫ f)).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (k ≫ f)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (j ≫ f)
  have := quasiSeparatedSpace_of_quasiSeparated (k ≫ f)
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have : LocallyOfFinitePresentation f :=
    IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) h.cover
      (Bool.rec hj.toLocallyOfFinitePresentation hk.toLocallyOfFinitePresentation)
  exact .mk

variable {U' X' Y' Z' W' : Scheme.{u}}
  {a' : U' ⟶ X'} {b' : U' ⟶ Y'} {j' : X' ⟶ Z'} {k' : Y' ⟶ Z'}
  {u : U' ⟶ U} {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {s : W' ⟶ W}

lemma pull (hj : IsPullback x j' j z) (hk : IsPullback y k' k z)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y)
    (e : a' ≫ j' = b' ≫ k') :
    OpenPair a' b' j' k' where
  sq := by
    refine (IsPullback.of_right ?_ e.symm hk).flip
    rw [← hb, ← hj.w]
    exact ha.paste_horiz h.sq.flip
  left := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj h.left
  right := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hk h.right
  covers t := by
    have e₁ := Scheme.image_preimage_eq_of_isPullback hj Set.univ
    have e₂ := Scheme.image_preimage_eq_of_isPullback hk Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e₁ e₂
    rw [e₁, e₂]
    exact h.covers _

lemma cartesian_glue (h' : OpenPair a' b' j' k') {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (hj : IsPullback x (j' ≫ f') (j ≫ f) s)
    (hk : IsPullback y (k' ≫ f') (k ≫ f) s)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y) :
    ∃ z, IsPullback z f' f s ∧ j' ≫ z = x ≫ j ∧ k' ≫ z = y ≫ k := by
  have sq := IsPullback.of_hasPullback f s
  obtain ⟨ι, ιl, ιr⟩ := sq.exists_lift (x ≫ j) _ ((Category.assoc ..).trans hj.w)
  obtain ⟨κ, κl, κr⟩ := sq.exists_lift (y ≫ k) _ ((Category.assoc ..).trans hk.w)
  have pair : OpenPair a' b' ι κ := by
    refine h.pull (.of_bot ?_ ιl.symm sq) (.of_bot ?_ κl.symm sq) ha hb ?_
    · rw [ιr]
      exact hj
    · rw [κr]
      exact hk
    · apply sq.hom_ext
      · rw [Category.assoc, ιl, Category.assoc, κl,
          ← Category.assoc, ← ha.w, Category.assoc, h.sq.w, ← Category.assoc, hb, Category.assoc]
      · rw [Category.assoc, ιr, Category.assoc, κr, h'.sq.w_assoc]
  let i := IsPushout.isoIsPushout _ _ h'.pushout pair.pushout
  have ej : j' ≫ i.hom = ι := IsPushout.inl_isoIsPushout_hom ..
  have ek : k' ≫ i.hom = κ := IsPushout.inr_isoIsPushout_hom ..
  have hi : IsPullback i.hom f' (pullback.snd f s) (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id]
      apply h'.pushout.hom_ext
      · rw [← Category.assoc, ej, ιr]
      · rw [← Category.assoc, ek, κr]⟩
  have hc := hi.paste_horiz sq
  rw [Category.id_comp] at hc
  exact ⟨_, hc, by rw [← Category.assoc, ej, ιl], by rw [← Category.assoc, ek, κl]⟩

omit h in
lemma of_pushout (a : U ⟶ X) (b : U ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b] :
    OpenPair a b (pushout.inl a b) (pushout.inr a b) := by
  have hj : IsOpenImmersion (pushout.inl a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
  have hk : IsOpenImmersion (pushout.inr a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))
  refine ⟨IsOpenImmersion.isPullback _ _ _ _ pushout.condition.symm ?_, hj, hk, ?_⟩
  · ext y
    change pushout.inr a b y ∈ Set.range (pushout.inl a b) ↔ y ∈ Set.range b
    constructor
    · rintro ⟨x, e⟩
      obtain ⟨k, f, g, t, -, ht⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span a b) (i := .left) (j := .right)).mp e
      cases g
      · cases f
      · exact ⟨t, ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨a t, by rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply]⟩
  · intro z
    obtain ⟨i, t, e⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) z
    rcases i with (_ | (_ | _))
    · rw [← colimit.w _ WalkingSpan.Hom.fst, Scheme.Hom.comp_apply] at e
      exact Or.inl ⟨_, e⟩
    · exact Or.inl ⟨_, e⟩
    · exact Or.inr ⟨_, e⟩

end OpenPair

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {S : Tower I} [S.Good]

omit [Stages I] [S.Good] in
lemma DescendsWith.comp_cartesian {T : Tower I} {f : X ⟶ T.obj ⊤} (hf : T.DescendsWith ⊤ f)
    {g : ∀ i, T.obj i ⟶ S.obj i} (hg : T.Cartesian S g) (hl : ∀ i, IsFP (g i)) :
    S.DescendsWith ⊤ (f ≫ g ⊤) :=
  hf.mono fun _ ⟨_, _, _, _, sq, _⟩ => ⟨_, _, _, inferInstance, sq.paste_vert (hg le_top), trivial⟩

lemma DescendsWith.precomp_open {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f)
    (a : X ⟶ Y) [IsOpenImmersion a] [CompactSpace X] :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    (((descendsWith_open a).weaken (fun _ _ _ => trivial)).comp_cartesian hg hl)

lemma descendsWith_glue [CompactSpace U]
    {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)
    {f : Z ⟶ S.obj ⊤} (hj : S.DescendsWith ⊤ (j ≫ f)) (hk : S.DescendsWith ⊤ (k ≫ f)) :
    S.DescendsWith ⊤ f := by
  -- Descend U to get a cartesian family over a tail.
  have := h.open_a
  obtain ⟨i, hi, hi'⟩ := (hj.precomp_open a).family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e₀⟩ := hi' hi
  have ea : a ≫ j ≫ f = g ⊤ := (eq_of_heq e₀).symm
  have eb : b ≫ k ≫ f = g ⊤ := (h.sq.w_assoc f).symm.trans ea
  have := hg.good hl
  apply (DescendsWith.iff_after hi).mpr
  unfold DescendsWith
  -- Spread the two factorizations separately.
  filter_upwards [hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hj) (Q := @IsOpenImmersion) h.open_a ea,
    hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hk) (Q := @IsOpenImmersion) h.flip.open_a eb]
  rintro m ⟨_, f₁, a₁, x, e₁, hf₁, -, _, sq₁, sqa⟩ ⟨_, f₂, b₁, y, e₂, hf₂, -, _, sq₂, sqb⟩
  -- Glue at stage m by open pushout.
  have pair := OpenPair.of_pushout a₁ b₁
  obtain ⟨f₀, rfl, rfl⟩ := pair.pushout.exists_desc f₁ f₂ (e₁.trans e₂.symm)
  obtain ⟨_, sq, -⟩ := pair.cartesian_glue h sq₁ sq₂ sqa sqb.w
  exact ⟨_, _, _, pair.isFP _ hf₁ hf₂, sq, trivial⟩

omit [S.Good] in
lemma DescendsWith.isFP {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : IsFP f := by
  obtain ⟨_, _, _, _, _, sq, _⟩ := Filter.Eventually.exists hf
  exact MorphismProperty.of_isPullback (P := @IsFP) sq inferInstance

lemma DescendsWith.compactSpace {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : CompactSpace X := by
  have := hf.isFP
  exact QuasiCompact.compactSpace_of_compactSpace f

lemma descendsWith_sup [QuasiSeparatedSpace X] (f : X ⟶ S.obj ⊤)
    (V W : X.Opens) (hv : S.DescendsWith ⊤ (V.ι ≫ f)) (hw : S.DescendsWith ⊤ (W.ι ≫ f)) :
    S.DescendsWith ⊤ ((V ⊔ W).ι ≫ f) := by
  have e : V ≤ V ⊔ W := le_sup_left
  have e' : W ≤ V ⊔ W := le_sup_right
  let j := X.homOfLE e
  let k := X.homOfLE e'
  have pair : OpenPair (pullback.fst j k) (pullback.snd j k) (X.homOfLE e) (X.homOfLE e') := by
    refine ⟨.of_hasPullback _ _, inferInstance, inferInstance, ?_⟩
    intro z
    change z ∈ (X.homOfLE e).opensRange ∨ z ∈ (X.homOfLE e').opensRange
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    exact z.2
  have := hv.compactSpace
  have := hw.compactSpace
  have := quasiSeparatedSpace_of_quasiSeparated (V ⊔ W).ι
  have := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst (X.homOfLE e) (X.homOfLE e'))
  exact descendsWith_glue pair
    (by rw [Scheme.homOfLE_ι_assoc]; exact hv)
    (by rw [Scheme.homOfLE_ι_assoc]; exact hw)

/-- Local criterion using the preimages of affine opens under a map. -/
lemma descendsWith_of_affineCover [QuasiSeparatedSpace X] [CompactSpace W]
    (f : X ⟶ S.obj ⊤) (g : X ⟶ W)
    (h : ∀ V : W.Opens, IsAffineOpen V → S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f)) :
    S.DescendsWith ⊤ f := by
  have claim (V : W.Opens) (hc : IsCompact (V : Set W)) :
      S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f) := by
    refine compact_open_induction_on V hc (h _ (isAffineOpen_bot _)) ?_
    intro U _ A hu
    rw [Scheme.Hom.preimage_sup]
    exact descendsWith_sup _ _ _ hu (h A A.2)
  have ht := claim ⊤ isCompact_univ
  rw [Scheme.Hom.preimage_top] at ht
  -- transfer along iso
  let i := X.topIso.hom
  have := ht.compactSpace
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (inv i)
  exact (IsIso.inv_hom_id_assoc i f) ▸ ht.precomp_open (inv i)

lemma descendsWith_affine_target [IsAffine (S.obj ⊤)]
    (f : X ⟶ S.obj ⊤) [IsFP f] : S.DescendsWith ⊤ f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f (𝟙 X)
  intro V hv
  have : IsAffine V := hv
  exact fixedModel_descendsWith (fixedModel_top_affine (V.ι ≫ f))

lemma descendsWith_factor [IsAffine Y] (a : X ⟶ Y) [IsFP a]
    {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f) :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr ((descendsWith_affine_target a).comp_cartesian hg hl)

/-- Any finitely presented morphism up top descends. -/
lemma descendsWith_fp (f : X ⟶ S.obj ⊤) [IsFP f] :
    S.DescendsWith ⊤ f := by
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f f
  intro V hv
  have : IsAffine V := hv
  have : IsFP (f ∣_ V) := IsZariskiLocalAtTarget.restrict (P := @IsFP) inferInstance _
  rw [← (isPullback_morphismRestrict f V).w]
  exact descendsWith_factor _ ((descendsWith_open _).weaken (fun _ _ _ => trivial))

end Tower

theorem Approximation.assemblyStep : Approximation.{u} where
  descends := by
    intro _ _ _ _ _ _ _ f _
    exact (Tower.descendsWith_fp f).mono fun _ ⟨_, _, _, h, sq, _⟩ => ⟨_, _, _, h, sq⟩

end OAI.NumberTheory.Transcendence.Spread
