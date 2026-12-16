module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Separated schemes of finite type over S

A category wrapper over `S : Scheme`, with lightweight projections.
-/
@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X S T Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

/-- Separated and of finite type. -/
@[mk_iff] class IsSFT (f : X ⟶ S) : Prop extends
  IsSeparated f, QuasiCompact f, LocallyOfFiniteType f

/-- Point over a base point. -/
abbrev Scheme.Hom.fiberPt (π : X ⟶ S) (s : S.pt R) :=
  {x : X.pt R // π.pt x = s}

/-- Separated schemes of finite type over S. -/
structure SFT (S : Scheme.{u}) where
  X : Scheme.{u}
  π : X ⟶ S
  [sft : IsSFT π]

namespace SFT

attribute [instance] sft

structure Hom (A B : SFT S) where
  hom : A.X ⟶ B.X
  over : hom ≫ B.π = A.π

variable {A B C : SFT S}

attribute [reassoc (attr := simp)] Hom.over

end SFT

end AlgebraicGeometry
