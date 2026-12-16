module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

/-! # Tate thesis — interface for Eisenstein series

Assembly node `Thesis.Theory`. Also see independent `Thesis.LTheory` for
Hecke continuation.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis



open CFT

universe u

variable {K : Type u} [Field K] [NumberField K]

lemma hasProd_places {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) {p : M} (h : HasProd (fun v => f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * p) := by
  let e : InfinitePlace K ⊕ FinPlace K ≃ Place K :=
    { toFun := Sum.elim Place.inf Place.fin
      invFun := fun v =>
        match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  apply e.hasProd_iff.mp
  exact HasProd.sum (hasProd_fintype _) h

end OAI.NumberTheory.Transcendence.Arith.Thesis
