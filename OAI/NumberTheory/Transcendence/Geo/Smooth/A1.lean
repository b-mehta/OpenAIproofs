module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-! # The affine line as affine space. Coordinate divisors.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

universe u

open Scheme

namespace AffineSpace

variable {ι : Type u}

lemma snc_coordIdeal (ι : Type u) [Finite ι] (S : Scheme.{u}) :
    (𝔸(ι; S) ↘ S).SNC (coordIdeal S) :=
  Hom.snc_iff.mpr fun x => .of_coord
    (fun _ => (fg_coordIdeal _ _).fgAt _) (chart x).coord
    Subtype.val_injective (fun _ => stalk_coordIdeal ..)

end AffineSpace

end AlgebraicGeometry
