module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Schematic density, closure

* Maps to schematic images are schematically dominant.
* Lifting and uniqueness against separated and closed maps.
* A criterion for closure to give a model.
-/

public section

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

variable {X Y Z W S T : Scheme.{u}}

lemma Scheme.Hom.ker_imageι (f : X ⟶ Y) : f.imageι.ker = f.ker :=
  f.ker.ker_subschemeι

namespace IsSchemeTheoreticallyDominant

instance (f : X ⟶ Y) : IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  rw [← f.toImage.ker_imageι, ← IsClosedImmersion.isIso_iff_ker_eq_bot]
  refine IsClosedImmersion.isIso_of_ker_eq _ f.imageι _ rfl ?_
  rw [Scheme.Hom.ker_comp, f.toImage.ker_imageι, ← Scheme.Hom.ker_comp,
    f.toImage_imageι, f.ker_imageι]

lemma ker_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant f] :
    (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

lemma isIso (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] [IsClosedImmersion f] :
    IsIso f := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

lemma ker_le (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) (e : f ≫ g = h ≫ i) :
    i.ker ≤ g.ker := by
  rw [← ker_comp f g, e]
  exact h.le_ker_comp i

lemma exists_lift (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) [IsClosedImmersion i] (e : f ≫ g = h ≫ i) :
    ∃ j : Y ⟶ W, j ≫ i = g :=
  ⟨_, IsClosedImmersion.lift_fac _ _ (ker_le f g h i e)⟩

attribute [local simp] pullback.lift_fst pullback.lift_snd

/-- Uniqueness of extensions when the codomain is separated. -/
lemma ext {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] (e : f ≫ s = g ≫ s)
    (i : W ⟶ X) [IsSchemeTheoreticallyDominant i] (h : i ≫ f = i ≫ g) : f = g := by
  obtain ⟨l, hl⟩ := exists_lift i (pullback.lift f g e) (i ≫ f) (pullback.diagonal s)
    (by ext <;> simp [h])
  have hl₁ : l = f := by simpa using hl =≫ pullback.fst _ _
  have hl₂ : l = g := by simpa using hl =≫ pullback.snd _ _
  exact hl₁.symm.trans hl₂

/--
If X over S embeds closed into the base change of Y along a flat monomorphism
and is schematically dense in Y (via a quasi-compact map),
then Y is in fact a model of X.
-/
lemma isPullback_of_lift_closed (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f p q u := by
  have hd := of_isPullback (f := f) (g := pullback.fst q u)
    (pX := 𝟙 X) (pY := pullback.lift f p e) (.of_horiz_isIso_mono ⟨by simp⟩)
  have := isIso (pullback.lift f p e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift f p e)) (by simp) (by simp)

end IsSchemeTheoreticallyDominant

end AlgebraicGeometry
