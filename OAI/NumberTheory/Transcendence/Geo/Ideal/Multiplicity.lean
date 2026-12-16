module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.LocalRing.Length
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Multiplicities for ideal sheaves

Colength in a stalk; finite precisely at a point outside support or generic
in support (locally noetherian case). Generic points in support of an
effective Cartier divisor have codimension one.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

open IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X}

namespace Hom

variable (i : Y ⟶ X) [IsClosedImmersion i]

lemma mem_support_ker (x : X) : x ∈ i.ker.support ↔ x ∈ Set.range i := by
  change x ∈ (i.ker.support : Set X) ↔ _
  rw [support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]

end Hom

end AlgebraicGeometry.Scheme
