module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
## Rigid approximation of linear observations

Consider the extended-real compactification of a finite-dimensional real vector space
obtained by observing some family of linear coordinates. Every point has a **rigid**
approximating net: each coordinate *finite* at the point can be imposed exactly. Indeed
the projection onto the finite-valued coordinates of a given point takes values in a
finite-dimensional space, so we can correct an approximating net into such a net via
a continuous linear section.

This will allow direct transfer of polyhedral predicates (including rules on sums of
momenta) from finite to compactified momentum space.
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox

/-- Extended reals approaching `t`; exactly equal to `t` if finite. -/
noncomputable def atValue (t : EReal) : Filter EReal :=
  𝓝 t ⊓ principal {u | t ≠ ⊥ → t ≠ ⊤ → u = t}

theorem atValue_le (t : EReal) : atValue t ≤ 𝓝 t :=
  inf_le_left

theorem eventually_eq (x : ℝ) : ∀ᶠ u in atValue x, u = ↑x := by
  have h : ∀ᶠ u in atValue x, (x : EReal) ≠ ⊥ → (x : EReal) ≠ ⊤ → u = ↑x :=
    (inf_le_right : atValue x ≤ _)
      (mem_principal_self _)
  exact h.mono fun _ hu ↦ hu (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/-- Both comparisons against an ordinary real eventually agree with the limit ones. -/
theorem eventually_cmp (t : EReal) (x : ℝ) :
    ∀ᶠ u in atValue t, (u ≤ ↑x ↔ t ≤ ↑x) ∧ (↑x ≤ u ↔ ↑x ≤ t) := by
  rcases lt_trichotomy t (x : EReal) with h|h|h
  · have h' : ∀ᶠ u in atValue t, u < ↑x :=
      atValue_le t (gt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_true hu.le h.le, iff_of_false hu.not_ge h.not_ge⟩
  · subst t
    exact (eventually_eq x).mono fun _ hu ↦ by subst_vars; exact ⟨.rfl, .rfl⟩
  · have h' : ∀ᶠ u in atValue t, ↑x < u :=
      atValue_le t (lt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_false hu.not_ge h.not_ge, iff_of_true hu.le h.le⟩

variable {E I α : Type*}

/-- Rigid approximation to a tuple `t` of extended-real values of observations. -/
noncomputable def approx (obs : I → E → EReal) (t : I → EReal) : Filter E :=
  ⨅ i, comap (obs i) (atValue (t i))

theorem tendsto_approx {f : α → E} {l : Filter α}
    {obs : I → E → EReal} {t : I → EReal} :
    Tendsto f l (approx obs t) ↔ ∀ i, Tendsto (fun x ↦ obs i (f x)) l (atValue (t i)) := by
  simp only [approx, tendsto_iInf, tendsto_comap_iff]
  rfl

theorem tendsto_obs (obs : I → E → EReal) (t : I → EReal) (i : I) :
    Tendsto (obs i) (approx obs t) (atValue (t i)) :=
  tendsto_approx.mp tendsto_id i

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Rigid approximation is possible as soon as topological approximation is. -/
theorem approx_neBot (obs : I → E →ₗ[ℝ] ℝ) {x : α → E} {l : Filter α} [l.NeBot]
    {t : I → EReal} (h : ∀ i, Tendsto (fun j ↦ ↑(obs i (x j))) l (𝓝 (t i))) :
    (approx (fun i x ↦ ↑(obs i x)) t).NeBot := by
  let F := {i // t i ≠ ⊥ ∧ t i ≠ ⊤}
  let P : E →ₗ[ℝ] F → ℝ := LinearMap.pi fun i => obs i
  let r : F → ℝ := fun i => (t i).toReal
  have hP : Tendsto (fun j => P (x j)) l (𝓝 r) := tendsto_pi_nhds.2 fun i =>
    EReal.tendsto_coe.1 (by simpa [P, r, EReal.coe_toReal i.2.2 i.2.1] using h i)
  have hr : r ∈ LinearMap.range P := (Submodule.isClosed_of_finiteDimensional _).mem_of_tendsto hP
    (.of_forall fun j => ⟨x j, rfl⟩)
  obtain ⟨S, hS⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  let v j : LinearMap.range P := P.rangeRestrict (x j) - ⟨r, hr⟩
  have hv : Tendsto v l (𝓝 0) := tendsto_subtype_rng.2 (by simpa [v] using hP.sub_const r)
  have hPS (j) : P (S (v j)) = v j := congrArg Subtype.val (LinearMap.congr_fun hS (v j))
  refine Tendsto.neBot (x := l) (f := fun j => x j - S (v j)) (tendsto_approx.2 fun i => ?_)
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall fun j h1 h2 => ?_)⟩
  · have hc := ((obs i ∘ₗ S).continuous_of_finiteDimensional.tendsto 0).comp hv
    have := (EReal.continuousAt_add (p := (t i, 0)) (.inr (by simp)) (.inr (by simp))).tendsto.comp
      ((h i).prodMk_nhds (EReal.tendsto_coe.2 (by simpa using hc.neg)))
    simpa [sub_eq_add_neg, Function.comp_def] using this
  · have : obs i (S (v j)) = obs i (x j) - r ⟨i, h1, h2⟩ := congrFun (hPS j) ⟨i, h1, h2⟩
    rw [map_sub, this]
    simp [r, EReal.coe_toReal h2 h1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox
