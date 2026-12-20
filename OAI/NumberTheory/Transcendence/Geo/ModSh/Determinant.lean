module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basis
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Compactness.Compact
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange

/-!
# Determinants of short exact sequences

For a short exact sequence of sheaf modules whose first and last terms
have stalkwise bases of sizes `a`, `c` respectively, we give the determinant
isomorphism `ModSh.detExact`. Use compatible bases and determinants of
block triangular matrices to construct and characterize it on stalks,
then deduce it is a sheaf morphism by that characterization.

Also the determinant isomorphism for a sum of lines (in the context of
`LineBundle`), and as a corollary the computation of the isomorphism class
for a module resolved by two sums of lines, or of line bundle powers:
`ModSh.det_quotient_lines`, `ModSh.det_quotient_powers`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped TensorProduct
open Module

namespace ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

/-- Twisting is tensoring with a line bundle. -/
def tensorTwist (M : ModSh R) (L : LineBundle R) :
    (L.toMod.tensor M).Equiv (M.twist L) where
  stalk x := TensorProduct.lid (R x) (M x)
  good := (tensor_map_iff (M := L.toMod) (N := M) (P := M.twist L)
      (fun x ↦ (TensorProduct.lid (R x) (M x)).toLinearMap)).mpr
    (by
      simp only [LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      exact Sheets.map₂_of_regAt fun _ _ _ ↦ LineBundle.RegAt.smul_twist (L := L) (M := M))

end ModSh

end OAI.NumberTheory.Transcendence
