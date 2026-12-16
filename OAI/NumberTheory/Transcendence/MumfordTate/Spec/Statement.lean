module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.UnitInterval
public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.An.HolFamily
public import OAI.NumberTheory.Transcendence.Geo.Log.Chart
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.GroupTheory.FreeAbelianGroup

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups

variable {K : Type} [Field K]

variable {s : K →+* ℂ} {n : Type} [DecidableEq n] [Fintype n]

variable {L : Type} [Field L] [Algebra K L]

/-- A family of proper hypersurfaces in transcendence-basis coordinates. -/
def Avoid {r : ℕ} (E : Set (MvPolynomial (Fin r) ℂ)) (x : Fin r → ℂ) : Prop :=
  ∀ p ∈ E, p.eval x ≠ 0

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
