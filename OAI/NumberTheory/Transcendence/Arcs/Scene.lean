module

public import OAI.NumberTheory.Transcendence.Arcs.BlockPairing
public import OAI.NumberTheory.Transcendence.Arcs.Radius
public import OAI.NumberTheory.Transcendence.Arcs.Row
public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.NumberTheory.Transcendence.Arcs.Conjugate
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix
open Filter Set Function Topology
open scoped Matrix.Norms.Elementwise

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- Setting for expanding-arcs dynamics (see module docstring). -/
structure Scene (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] where
  Marked : Type
  Γ : Type
  [metric : MetricSpace Marked]
  [meas : MeasurableSpace Marked]
  [borel : BorelSpace Marked]
  [second : SecondCountableTopology Marked]
  [group : Group Γ]
  [countable : Countable Γ]
  [deck : MulAction Γ Marked]
  [multi : MulAction (I → G) Marked]
  [radial : MulAction (I → Radius) Marked]
  [deck_iso : IsIsometricSMul Γ Marked]
  [deck_proper : ProperlyDiscontinuousSMul Γ Marked]
  [multi_cont : ContinuousSMul (I → G) Marked]
  [radial_cont : ContinuousSMul (I → Radius) Marked]
  [comm_deck_multi : SMulCommClass Γ (I → G) Marked]
  [comm_deck_radial : SMulCommClass Γ (I → Radius) Marked]
  [comm_multi_radial : SMulCommClass (I → G) (I → Radius) Marked]
  free (γ : Γ) (x : Marked) : γ • x = x → γ = 1

  ω : BlockPairing ι I
  V : Submodule ℂ (ι → ℂ)
  real_V : RealSubspace V
  split_V : ω.Splits V
  radical_V : ∀ u ∈ V, (∀ v ∈ V, ω.bilin u v = 0) → u ∈ ω.rad
  int_ω (j k) : ∃ n : ℤ, ω.mat j k = n

  p : Marked → ι → ℂ
  p_mem (x) : p x ∈ V
  local_p : IsLocalHomeomorph (fun x => (⟨p x, p_mem x⟩ : V))
  positive (x i) : 0 < ω.areas (p x) i

  ρ : Γ →* Matrix ι ι ℂ
  int_ρ (γ j k) : ∃ n : ℤ, ρ γ j k = n
  aligned_ρ (γ) : ω.Aligned (ρ γ)
  bilin_ρ (γ u v) : ω.bilin (ρ γ *ᵥ u) (ρ γ *ᵥ v) = ω.bilin u v
  fix_rad (γ) : ∀ u ∈ ω.rad, ρ γ *ᵥ u = u
  ρ_mem (γ) {u} : u ∈ V → ρ γ *ᵥ u ∈ V
  p_deck (γ : Γ) (x) : p (γ • x) = ρ γ *ᵥ p x
  p_multi (g : I → G) (x) : p (g • x) = ω.rows g (p x)
  p_radial (r : I → Radius) (x) :
    p (r • x) = ω.scale (fun i => ((r i : ℝ) : ℂ)) (p x)

  bilip (x : Marked) : ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ U, ∀ z ∈ U,
    dist (p y) (p z) ≤ C * dist y z ∧ dist y z ≤ C * dist (p y) (p z)
  distortion' (g : G) (x y : Marked) :
    dist ((fun _ : I => g) • x) ((fun _ : I => g) • y) ≤ stretch g ^ 2 * dist x y
  displacement' : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : Marked),
    dist ((fun _ : I => g) • x) x ≤ C * dist g 1

  agy : Marked → Seminorm ℂ (ι → ℂ)
  agy_pos (x) {u} : u ≠ 0 → 0 < agy x u
  continuous_agy : Continuous (fun t : Marked × (ι → ℂ) => agy t.1 t.2)
  agy_deck (γ : Γ) (x u) : agy (γ • x) (ρ γ *ᵥ u) = agy x u
  agy_stretch' (g : G) (x u) : agy ((fun _ : I => g) • x) u ≤ stretch g * agy x u

namespace Scene

attribute [instance] metric meas borel second group countable deck multi radial deck_iso
  deck_proper multi_cont radial_cont comm_deck_multi comm_deck_radial comm_multi_radial

variable (S : Scene ι I)


/-! ### Diagonal actions -/

attribute [simp] p_deck p_multi p_radial agy_deck

/-! ### Periods -/

lemma lc_of_local {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [LocallyCompactSpace B] {f : A → B} (h : IsLocalHomeomorph f) :
    LocallyCompactSpace A := by
  have : WeaklyLocallyCompactSpace A := by
    constructor; intro a
    obtain ⟨e, ha, _⟩ := h a
    have := e.open_target.locallyCompactSpace
    have := e.toHomeomorphSourceTarget.isOpenEmbedding.locallyCompactSpace
    obtain ⟨K, hK, haK⟩ := exists_compact_mem_nhds (⟨a, ha⟩ : e.source)
    exact ⟨_, hK.image continuous_subtype_val,
      e.open_source.isOpenMap_subtype_val.image_mem_nhds haK⟩
  infer_instance

end Scene
end OAI.NumberTheory.Transcendence.Arcs
