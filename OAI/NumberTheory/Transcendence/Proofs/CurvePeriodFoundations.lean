module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.Sheets
public import OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import OAI.NumberTheory.Transcendence.Curves.Punctured
import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
import OAI.NumberTheory.Transcendence.Curves.Localization.Defs
import OAI.NumberTheory.Transcendence.Shared.JetMat
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import OAI.NumberTheory.Transcendence.Shared.MatOp
import OAI.NumberTheory.Transcendence.Curves.Localization.Poly
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
import Mathlib.Analysis.Normed.Ring.Ultra
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.Shared.TaylorShift
import OAI.NumberTheory.Transcendence.Curves.Continuation.Accuracy
import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Cover.Tame
import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
import Mathlib.Topology.Subpath
import Mathlib.Data.Set.Card
import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Transcendence.Geo.Point.Local
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.FiveLemma
import OAI.NumberTheory.Transcendence.Curves.Paths.Riemann
import OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.Analytic
import OAI.NumberTheory.Transcendence.Curves.RCost.Split
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap
import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
import OAI.NumberTheory.Transcendence.Arith.Gauge.Defs
import OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
import OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs
import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
import OAI.NumberTheory.Transcendence.Curves.Cover.Branch
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Basic

/-! # Curve Period Foundations -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{0})

theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep)

theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    OAI.NumberTheory.Transcendence.Curves.ProGalois :=
  @OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
