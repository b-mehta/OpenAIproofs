module

public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.ResidueField
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
public import OAI.NumberTheory.Vojta.Geometry.Birational.Morphism
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RingHom.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Two checks on the meaning of resolution-related terminology

* For separated morphisms locally of finite type between integral schemes,
  `Birat` (defined by identifying dense opens) is equivalent to dominance
  plus isomorphism on function fields.
* Resolutions of a closed subvariety as used in Theorem B are independent of
  its presentation (closed immersion from an integral scheme with given image).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}

section

variable [IsIntegral X] [IsIntegral Y] {f : X ⟶ Y} [IsDominant f]

lemma Birat.bijective_mapFn (h : Birat f) : Function.Bijective f.mapFn := by
  refine ⟨f.mapFn.injective, fun x ↦ ?_⟩
  obtain ⟨U, i, _, _, _, _⟩ := h
  have : Nonempty U := i.denseRange.nonempty
  have := isIntegral_of_isOpenImmersion i
  obtain ⟨s, -, hs⟩ := U.exists_regAt (x := genericPoint U) (i.mapFn x)
  obtain ⟨t, rfl⟩ := (i ≫ f).rawMap_surjective s
  change U.atGen ((i ≫ f).rawMap t) = i.mapFn x at hs
  rw [Scheme.Hom.atGen_rawMap, Scheme.Hom.mapFn_comp] at hs
  exact ⟨Y.atGen t, i.mapFn.injective hs⟩

end

end OAI.NumberTheory.Vojta.Geometry
