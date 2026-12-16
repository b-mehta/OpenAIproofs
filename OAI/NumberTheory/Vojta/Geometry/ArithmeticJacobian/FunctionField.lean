module

import Mathlib.RingTheory.Unramified.Field
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-!
# Dlog Jacobians for function-field coordinates

Preparations for the last step toward Theorem A, obtaining the height
inequality from the number field Jacobian bound.
* Represent function-field elements at varying points converging to the
  generic point.
* Finite atlas of rational functions giving Jacobians which realise frames.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

variable {X : Scheme.{0}} [IsIntegral X]

local notation "η" => genericPoint X
local notation "K" => X.Fn

open KaehlerDifferential

private lemma rat_dlog_change {k L : Type} [Field k] [NumberField k]
    [Field L] [CharZero L] [Algebra k L]
    {n : ℕ} (b : Module.Basis (Fin n) L Ω[L⁄k]) :
    ∃ b' : Module.Basis (Fin n) L Ω[L⁄ℚ], ∀ f : Fin n → L,
      b'.det (fun i => dlog ℚ (f i)) = b.det (fun i => dlog k (f i)) := by
  have := Algebra.FormallyUnramified.of_isSeparable ℚ k
  have hin : Function.Injective (map ℚ k L L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map ℚ k L x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  let e := LinearEquiv.ofBijective (map ℚ k L L) ⟨hin, map_surjective _ _ _⟩
  refine ⟨b.map e.symm, fun f => ?_⟩
  rw [Module.Basis.det_map, LinearEquiv.symm_symm]
  congr 1
  funext i
  change map ℚ k L L ((f i)⁻¹ • D ℚ L (f i)) = (f i)⁻¹ • D k L (f i)
  rw [map_smul, map_D]
  rfl

/-- A rational function represented by a unit near a given point. -/
def UnitAt (c : X) (a : K) : Prop :=
  ∃ u : X.Rawˣ, X.RegAt c u ∧ X.atGen u = a

lemma UnitAt.eventually {c : X} {a : K} (ha : UnitAt c a) :
    ∀ᶠ z in 𝓝 c, UnitAt z a := by
  obtain ⟨u, hu, hu'⟩ := ha
  exact hu.eventually.mono (fun _ hz => ⟨u, hz, hu'⟩)

lemma generic_frame (L : X.Line) (s : K) (hs : s ≠ 0) :
    ∃ u : X.Rawˣ, L.RegAt η u.val ∧ X.atGen u = s := by
  obtain ⟨g, hg, e⟩ := L.sheets.exists_regAt s
  change L.RegAt η g at hg
  have hu : IsUnit (g η) := e.symm ▸ isUnit_iff_ne_zero.mpr hs
  exact ⟨_, hg.unitize hu, (LineBundle.unitize_apply hu).trans e⟩

variable [CharZero X.Fn]

/-- A common trivialization at the generic point, and finitely many frames
covering `X` represented by dlog Jacobians w.r.t. that trivialization.
Away from `D` the frame can be chosen using only units. -/
structure Atlas (L : X.Line) (D : Set X) where
  n : ℕ
  b : Module.Basis (Fin n) K Ω[K⁄ℚ]
  refFrame : X.Rawˣ
  A : Type
  [finite_A : Fintype A]
  f : A → Fin n → K
  nonzero : ∀ a i, f a i ≠ 0
  frame : A → X.Rawˣ
  ratio : ∀ a, X.RegAt η (refFrame⁻¹.val * (frame a).val) ∧
    X.atGen (refFrame⁻¹.val * (frame a).val) = b.det (fun i => dlog ℚ (f a i))
  cover : ∀ c, ∃ a, L.RegAt c (frame a).val ∧ (c ∉ D → ∀ i, UnitAt c (f a i))

attribute [instance] Atlas.finite_A

namespace Atlas
variable {L : X.Line} {D : Set X} (T : Atlas L D)

instance : Nonempty T.A := (T.cover η).nonempty

lemma det_ne_zero (a : T.A) : T.b.det (fun i => dlog ℚ (T.f a i)) ≠ 0 := by
  rw [← (T.ratio a).2]
  exact ((T.refFrame⁻¹ * T.frame a).isUnit.map X.atGen).ne_zero

end Atlas

open TopologicalSpace

private lemma fin_cover {X : Type} [TopologicalSpace X] [NoetherianSpace X] (D : Set X)
    (P Q : X → X → Prop)
    (hP : ∀ c, ∀ᶠ z in 𝓝 c, P c z)
    (hQ : ∀ c ∉ D, ∀ᶠ z in 𝓝 c, Q c z) :
    ∃ s : Finset X, ∀ z, ∃ c ∈ s, P c z ∧ (z ∉ D → Q c z) := by
  classical
  obtain ⟨s, -, hs⟩ := (NoetherianSpace.isCompact D).elim_nhds_subcover
    (fun c => {z | P c z}) (fun c _ => hP c)
  obtain ⟨t, -, ht⟩ := (NoetherianSpace.isCompact Dᶜ).elim_nhds_subcover
    (fun c => {z | P c z ∧ Q c z}) (fun c hc => (hP c).and (hQ c hc))
  refine ⟨s ∪ t, fun z => ?_⟩
  by_cases h : z ∈ D
  · obtain ⟨c, hc, hP⟩ := Set.mem_iUnion₂.mp (hs h)
    exact ⟨c, Finset.mem_union_left _ hc, hP, fun hn => (hn h).elim⟩
  · obtain ⟨c, hc, hPQ⟩ := Set.mem_iUnion₂.mp (ht h)
    exact ⟨c, Finset.mem_union_right _ hc, hPQ.1, fun _ => hPQ.2⟩

lemma atlas_of_relative [NoetherianSpace X] {L : X.Line} {D : Set X}
    {k : Type} [Field k] [NumberField k] [Algebra k K]
    (n : ℕ) (b : Module.Basis (Fin n) K Ω[K⁄k]) (s : K) (hs : s ≠ 0)
    (h : ∀ c : X, ∃ (f : Fin n → K) (u : X.Rawˣ),
      (∀ i, f i ≠ 0) ∧ L.RegAt c u.val ∧
      X.atGen u = s * b.det (fun i => dlog k (f i)) ∧
      (c ∉ D → ∀ i, UnitAt c (f i))) :
    Nonempty (Atlas L D) := by
  obtain ⟨b', hb'⟩ := rat_dlog_change b
  obtain ⟨ν, hν, hν'⟩ := generic_frame L s hs
  choose f u hn hr hu hf using h
  obtain ⟨S, hS⟩ := fin_cover D (fun c z => L.RegAt z (u c).val) (fun c z => ∀ i, UnitAt z (f c i))
    (fun c => (hr c).eventually)
    (fun c hc => eventually_all.mpr (fun i => (hf c hc i).eventually))
  refine ⟨⟨n, b', ν, S, fun c => f c, fun c => hn c, fun c => u c, fun c => ⟨?_, ?_⟩, ?_⟩⟩
  · apply hν.frame_iff'.mp
    exact ((hr c.val).eventually.filter_mono (genericPoint_specializes _)).self_of_nhds
  · rw [hb', map_mul, hu, ← hν']
    exact Units.inv_mul_cancel_left (Units.map X.atGen.toMonoidHom ν) _
  · intro z
    obtain ⟨c, hc, h⟩ := hS z
    exact ⟨⟨c, hc⟩, h⟩

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
