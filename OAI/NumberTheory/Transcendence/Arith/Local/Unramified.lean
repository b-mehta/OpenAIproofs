module

public import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Unramified extensions

For an intermediate field, lying in the inertia-fixed field is equivalent
to having all nonzero norms in integral powers of p. For finite extensions
it is equivalent to having degree equal to the residue degree.

We also discuss Frobenius on roots of unity, the maximal unramified
extension (including its completion), and monogenicity.

See headers `Local.Basic`, `Local.Action` for scoped instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology


variable {p : ℕ} [Fact p.Prime]

/-! ### Roots of unity -/

namespace IsGeoFrob

variable {g : GQp p} {q : ℕ}

theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)

theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)

end IsGeoFrob

/-! ### Monogenicity -/

/-! ### Unramified norm characterization -/

variable {F : IntermediateField ℚ_[p] (Qpbar p)}

theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..

theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']

variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))

theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]

end OAI.NumberTheory.Transcendence.Arith.Local
