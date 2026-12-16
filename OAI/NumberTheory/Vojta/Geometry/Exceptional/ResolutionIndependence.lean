module

public import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Independence of resolution

Comparing log canonical bundles (cf. [L] “Comparison on a resolved graph”,
and discussion of the definition of log general type).
For a proper birational morphism of smooth pairs with NC boundary and
reduced total-transform SNC upstairs, the log canonical upstairs differs from
the pullback of log canonical downstairs by an effective exceptional divisor.
Thus in the projective case log bigness is unchanged. Relate arbitrary resolutions
by a common resolution.

Also stability under base change by field extensions.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}}

lemma etaleAt_of_mem_isoLocus {f : Y ⟶ X} {y : Y} (h : f y ∈ isoLocus f) : f.EtaleAt y := by
  apply Scheme.Hom.EtaleAt.of_open (f := (f ⁻¹ᵁ isoLocus f).ι) (x := ⟨y, h⟩)
  rw [← morphismRestrict_ι]
  exact Scheme.Hom.etaleAt _ _

namespace CanonicalSpec

variable (canon : CanonicalSpec)
include canon

variable {π : X ⟶ Sp k} {D : Set X}

lemma discrepancy_effExceptional (f : Y ⟶ X)
    [Smooth π] [PreconnectedSpace X] [PreconnectedSpace Y]
    (h : NC π D) (h' : SNC (f ≫ π) (f ⁻¹' D)) :
    EffExceptional f (logCanonical (f ≫ π) (f ⁻¹' D) / f.lineMap (logCanonical π D)) := by
  have := h'.smooth
  obtain ⟨s, hs, hu⟩ := canon.discrepancy f h h' (constRdim _) (constRdim _)
  exact ⟨s, hs, fun y hy ↦ hu y (etaleAt_of_mem_isoLocus hy)⟩

end CanonicalSpec
end OAI.NumberTheory.Vojta.Geometry
