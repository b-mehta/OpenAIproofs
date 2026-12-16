module

public import OAI.NumberTheory.EffectiveVojta.Transfer.JetInterpretation

/-!
# Small perturbations independent over the small field

For each positive standard integer `N`, construct infinitely many
integral elements of height at most `H / N` that are algebraically
independent over the subfield of elements of height `o(H)`.

Choose rationally independent values of a rescaled logarithmic
absolute value at one prime. Each nonzero monomial with coefficients
in the small field then has a distinct value.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

/-- Extra laws used to finish going from integers to rationals. -/
class Finishing (M : ManySortedModel C) [M.Basic] : Prop extends AuxiliaryLaws M where
  exists_st (r : ℝ) : ∃ x : M.R, Limited x ∧ st x = r
  integer {x : M.Z} : Limited (M.ofInt x : M.R) → ∃ z : ℤ, x = z

variable (h : Unlimited H) {N : ℕ} (hN : 0 < N)

def Noise (H : M.R) (N : ℕ) (x : M.Q) : Prop :=
  x ≠ 0 ∧ Whole x ∧ M.height x ≤ H / N

include hN

theorem Noise.modest {x} (hx : Noise H N x) : x ∈ M.modestField .rat h :=
  (Modest.self h.nonneg).of_le (M.height_nonneg _)
    (hx.2.2.trans (div_le_self h.nonneg (Nat.one_le_cast.mpr hN)))

theorem noise [Finishing M] : ∃ u : ℕ → M.Q, (∀ i, Noise H N (u i)) ∧
    AlgebraicIndependent (small h) u := by
  obtain ⟨v, hv, grid⟩ := AuxiliaryLaws.grid (M := M)
  have mod {x} (hx : x ∈ M.modestField .rat h) : Modest H (M.logAbs x v) :=
    hx.of_abs_le ((v.abs_logAbs_rat_le x).trans (le_abs_self _))
  refine exists_independent_of_slopes v.abv (v.isNonarchimedean hv) (M.modestField .rat h)
    (fun a => ?_) (fun x => st (M.logAbs x v / H)) (fun x y e => by simp [logAbs_apply, e])
    (fun a => ?_) (fun x hx y hy hx0 hy0 => ?_) (Noise H N) (neg_lt_zero.2 (inv_pos.2
      (Nat.cast_pos.2 hN))) fun r hr => ?_
  · exact a.2.modest
  · exact (a.2.of_abs_le ((v.abs_logAbs_rat_le _).trans (le_abs_self _))).st_div_eq_zero
  · rw [logAbs_mul hx0 hy0, Cost.add_apply, add_div]
    exact (mod hx).limited_div.st_add (mod hy).limited_div
  obtain ⟨L, hL, hst⟩ := Finishing.exists_st (M := M) (-r)
  have L0 : 0 < L := Limited.lt .zero hL (by simp [hst, hr.2])
  have L1 : L < ((N⁻¹ : ℚ) : M.R) := hL.lt (.ratCast _) (by simpa [hst, neg_lt] using hr.1)
  obtain ⟨x, hx, x0, hxH, hxL⟩ := grid (L * H) (mul_nonneg L0.le h.nonneg)
  have nx : Noise H N x := ⟨x0, hx, hxH.trans (by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using L1.le) h.nonneg)⟩
  refine ⟨x, nx.modest h hN, x0, nx, ?_⟩
  have e : M.logAbs x v / H = -L + (L * H + M.logAbs x v) / H := by
    rw [add_div, mul_div_cancel_right₀ _ h.pos.ne', neg_add_cancel_left]
  have t := ((Limited.of_abs_le (.natCast 1) (by simpa using hxL)).little h).tiny_div
  rw [e, hL.neg.st_add t.limited, st_neg, hst, neg_neg, t.st_eq_zero, add_zero]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
