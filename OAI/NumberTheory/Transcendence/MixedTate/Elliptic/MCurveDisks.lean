module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous

/-!
# Uniformization and disks

Let H be a finite index neat subgroup of SL₂(ℤ) (e.g. contained in
Γ₁(M), M≥5, or Γ(M), M≥3).
On any compact smooth curve with an open ℍ / H and finite frontier,
disk parameters for cusps.

The cusp q-disk of the correct width is a chart on the punctured disk
near 0 by elementary fundamental domain calculations. It has no cluster
points in the open as q → 0. So by connectedness it tends to a limit;
this gives the extension over 0. Being injective, it is again a chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology Set UpperHalfPlane CongruenceSubgroup MatrixGroups
open OAI.NumberTheory.Transcendence.Analytic

/-! ## Curve charts -/

variable {X : Type*} [TopologicalSpace X] [Plots X]

/-- A locally injective holomorphic map of curves is locally an isomorphism. -/
lemma chartAt_of_univalent_complex {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    {s : Set ℂ} (hs : s ∈ 𝓝 z) (hi : InjOn f s) :
    ChartAt f z := by
  let g := Function.invFunOn f s
  have left : LeftInvOn g f s := hi.leftInvOn_invFunOn
  have nonconst (w : ℂ) (hw : s ∈ 𝓝 w) :
      ¬ ∀ᶠ y in 𝓝 w, f y = f w := by
    intro h
    obtain ⟨y, ⟨hy,e⟩,ne⟩ := (((eventually_mem_set.mpr hw).and h).filter_mono
      (nhdsWithin_le_nhds (s := {w}ᶜ)) |>.and (eventually_mem_nhdsWithin)).exists
    exact ne (hi hy (mem_of_mem_nhds hw) e)
  have map (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) :
      map f (𝓝 w) = 𝓝 (f w) :=
    le_antisymm ha.continuousAt
      (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left (nonconst w hw))
  have d : ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0 := by
    refine hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro h
    obtain ⟨u,hu,op,hz⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
    have ho := op.isOpen_inter_preimage_of_deriv_eq_zero
      (fun w hw => (hu hw).1.differentiableAt.differentiableWithinAt)
      (fun w hw => (hu hw).2) {f z}
    exact nonconst z hs ((ho.eventually_mem ⟨hz,rfl⟩).mono fun _ hw => hw.2)
  have rg : ∀ᶠ y in 𝓝 (f z), f (g y) = y := by
    rw [←map z hs hf, eventually_map]
    filter_upwards [hs] with w hw
    rw [left hw]
  have cg (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) : ContinuousAt g (f w) := by
    rw [ContinuousAt, ← map w hw ha, tendsto_map'_iff, left (mem_of_mem_nhds hw)]
    exact tendsto_id.congr' (by filter_upwards [hw] with y hy; exact (left hy).symm)
  have dg : ∀ᶠ y in 𝓝[≠] (f z), DifferentiableAt ℂ g y := by
    rw [eventually_nhdsWithin_iff]
    have eh := rg.eventually_nhds
    rw [←map z hs hf, eventually_map] at eh ⊢
    filter_upwards [eh, eventually_mem_nhds_iff.mpr hs, hf.eventually_analyticAt,
      eventually_nhdsWithin_iff.mp d] with w hw hu ha hn hne
    have hd := hn (show w ≠ z from ne_of_apply_ne f hne)
    refine (HasDerivAt.of_local_left_inverse (cg w hu ha) ?_ hd hw).differentiableAt
    rw [left (mem_of_mem_nhds hu)]
    exact ha.differentiableAt.hasDerivAt
  have ag := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt dg
    (cg z hs hf)
  exact .of_inverse g (holAt_iff.mpr hf) (holAt_iff.mpr ag)
    (by filter_upwards [hs] with y hy; exact left hy) rg

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
