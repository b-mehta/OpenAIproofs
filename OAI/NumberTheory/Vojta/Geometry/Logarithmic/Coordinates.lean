module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The usual local normal-crossings condition

To compare our representations of the headline statements with the problem's
geometric language. We express the usual étale chart definition directly with
mathlib affine space, étale morphisms and coordinate functions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- A system of étale coordinates identifying the set with the preimage
of the union of selected coordinate hyperplanes. -/
structure CrossingChart (f : X ⟶ S) (D : Set X) {ι : Type}
    (a : X ⟶ 𝔸(ι; S)) (J : Set ι) : Prop where
  finite : _root_.Finite ι
  etale : Etale a
  over : a ≫ 𝔸(ι; S) ↘ S = f
  mem_iff : ∀ x, x ∈ D ↔ ∃ i ∈ J, a x ∉ 𝔸(ι; S).basicOpen (AffineSpace.coord S i)

end OAI.NumberTheory.Vojta.Geometry
