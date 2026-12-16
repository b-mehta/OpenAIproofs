module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RingHom.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-!
# Modular curve models: interface

Used in the construction involving modular L-values.

We use a model of the compactified curve X₁(M), M ≥ 5, over ℚ with the cusp
at ∞ rational and with a rational q-expansion principle there. Over the
uncompactified curve we also use an elliptic curve with a rational section.
It has periods `Mz,1` (not `z,1`) and section given by `z`. Informally:
the base curve with its analytic uniformization is the curve classifying
embeddings of μ_M; our family is the quotient by the marked subgroup,
with a section from the duality pairing.

Instead of moduli descriptions or canonicity we use explicit analytic
properties throughout, and construct everything needed, including the
compactification and the rational structure, from scratch. `Model` collects
data and basic properties. There will be further data (regular functions
for dlog symbols). Existence statements and further properties (one-forms /
cusp forms identification) are separate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open UpperHalfPlane CongruenceSubgroup MatrixGroups
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open OAI.NumberTheory.Transcendence.Analytic

def ChartAt {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    (f : X → Y) (x : X) : Prop :=
  ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
