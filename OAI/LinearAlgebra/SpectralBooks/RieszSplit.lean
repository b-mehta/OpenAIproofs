import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Algebra.Order.Module.PositiveLinearMap

/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let F : C(X, ℝ) × C(X, ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.ker (LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _),
    L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp (Submodule.subtype _))⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (fun c hc p => by simp [B, ← smul_neg, norm_sup_zero_smul c hc.le, mul_left_comm, ← mul_add])
    (fun p q => by
      simp only [B, Prod.fst_add, Prod.snd_add, neg_add]
      nlinarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2), L.opNorm_nonneg])
    (fun ⟨(f, g), hfg⟩ => by
      obtain rfl : f = g := sub_eq_zero.mp hfg
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  have : IsOrderedAddMonoid C(X, ℝ) := ⟨fun _ _ h _ x ↦ by simpa using h x,
    fun _ _ h _ x ↦ by simpa using h x⟩
  refine ⟨.mk₀ (G.comp (LinearMap.inl ℝ _ _)) fun f hf ↦ ?_,
    .mk₀ (-G.comp (LinearMap.inr ℝ _ _)) fun f hf ↦ ?_, fun f ↦ ?_⟩
  · simpa [B, neg_nonpos.mpr hf] using (G.map_neg (f, 0)).symm.trans_le (hG _)
  · simpa [B, neg_nonpos.mpr hf] using hG (0, f)
  · change L f = G (f, 0) - -G (0, f)
    exact (hdiag ⟨(f, f), sub_self f⟩).symm.trans (by simp [← map_add])

end SpectralBooks
end LinearAlgebra
end OAI
