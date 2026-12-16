module

public import OAI.NumberTheory.EffectiveVojta.CutSolver.Existence
public import OAI.NumberTheory.EffectiveVojta.Algorithm.GenericContradiction
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Topology.Compactness.Compact
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.FunctionField

/-!
# Geometric criterion for proof search

`Algorithm.request` constructs a uniform search request from the arithmetic
Jacobian bound. `Algorithm.verified_of_sound` turns a sound partial recursive
search satisfying this request into the two solvers.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

-- Quotation validity contributes a large tree of instances.
set_option synthInstance.maxSize 12288 in
/-- Proof search request for both algorithms. -/
noncomputable def request (h : Transfer.ArithmeticEvent.{1}) :
    ManySortedModel.Request Promise Reject :=
  let r := task.ready (generic h)
  ⟨r.U, r.evt, fun i hi => r.ready i (promise hi)⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
