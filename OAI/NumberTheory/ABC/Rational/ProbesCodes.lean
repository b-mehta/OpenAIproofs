module

public import OAI.NumberTheory.ABC.Rational.Base
public import OAI.NumberTheory.ABC.Rational.Form
public import Mathlib.Data.Fintype.Option
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import OAI.NumberTheory.ABC.Rational.ProbesDigits
import Mathlib.Tactic.LinearCombination

section
-- merged from OAI.NumberTheory.ABC.Rational.BaseBounds

/-!
# Bounds for base parameters -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param
variable (P : Param)

theorem s_pos : 0 < (P.s : ℝ) := by
  have h := P.sbig.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) P.epos.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) P.epos.le

private theorem large : 10 ^ 10 ≤ P.eps * P.s := by
  -- Split a constant off the logarithm.
  have h := Real.log_le_self (show 0 ≤ (P.s : ℝ) / 10 ^ 10 by positivity)
  rw [Real.log_div P.s_pos.ne' (by positivity), Real.log_pow] at h
  have hc : Real.log (P.s : ℝ) ≤ 100 + P.s / 10 ^ 10 := by
    linarith only [h, Real.log_le_self (show (0 : ℝ) ≤ 10 by norm_num)]
  linarith only [P.sbig, P.ele, mul_le_mul_of_nonneg_left hc P.epos.le]

theorem s_mul : 10 ^ 6 ≤ P.eps * P.s :=
  (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 10).trans P.large

theorem s_lower : 10 ^ 10 ≤ (P.s : ℝ) :=
  P.large.trans (mul_le_of_le_one_left P.s_pos.le (by linarith only [P.ele]))

theorem one_le_s : 1 ≤ (P.s : ℝ) := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans P.s_lower

theorem k_lower : (P.s : ℝ) ≤ P.k := by
  apply le_trans _ P.klim
  simpa using pow_le_pow_right₀ P.one_le_s (by decide : 1 ≤ (10 : ℕ))

theorem one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.k_lower

theorem E_le : P.E ≤ P.s :=
  Nat.ceil_le.mpr <| (div_le_iff₀' P.epos).mpr ((by norm_num : (3 : ℝ) ≤ 10 ^ 6).trans P.s_mul)

theorem rho_pos : 0 < P.rho := one_div_pos.mpr (pow_pos P.s_pos _)

theorem rho_small : P.s * P.rho ≤ P.eps / 1000 := by
  unfold rho
  rw [mul_one_div, div_le_div_iff₀ (pow_pos P.s_pos _) (by norm_num)]
  calc
    _ ≤ (P.s : ℝ) ^ 2 * (10 ^ 6) := by
      gcongr
      · nlinarith [P.one_le_s]
      · norm_num
    _ ≤ (P.s : ℝ) ^ 2 * (P.eps * P.s) := mul_le_mul_of_nonneg_left P.s_mul (by positivity)
    _ = _ := by ring

theorem rho_le : P.rho ≤ P.eps / 1000 :=
  (le_mul_of_one_le_left P.rho_pos.le P.one_le_s).trans P.rho_small

end Param

end OAI.NumberTheory.ABC.Rational
end
end

end

section
-- merged from OAI.NumberTheory.ABC.Rational.Probe

/-!
# Statement for the arithmetic of the probes (§§4.2–3)

This interface packages the arithmetic estimates for a *single* bad
triple, with only a finite range of choices for its form. To use it on
a list, take a sublist with constant code (digit counts).

The certificate condition for the obstruction isn't included here:
it will be proved separately for the explicit Taylor-coefficient
matrices `Form.S`, assuming evaluations give the triple as specified
below, plus a suitable target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

namespace Param
variable (P : Param)

/-- Records digit counts minus one for each factor. -/
abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)

/-- Variables: base and digits for each factor.
We pad to fixed length independently of the code. -/
abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))

/-- Ordinary Taylor order for probe columns. -/
def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊

/-- Row/column dimension and aspect bounds, for any code. -/
structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))

end Param

end OAI.NumberTheory.ABC.Rational
end
end

end

/-!
# Polynomial forms determined by the codes

The code specifies the number of digits for each factor. This alone
determines our polynomials. For the coarse degree bound we don't even
need that the code actually comes from some triple.

Here we also collect a few numerical facts about the parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

variable (P : Param)

lemma ten_le_k : 10 ≤ (P.k : ℝ) :=
  (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)

lemma k_pos : 0 < (P.k : ℝ) := zero_lt_one.trans_le P.one_le_k

lemma eps_le_half : P.eps ≤ 1 / 2 := P.ele.trans (by norm_num)

lemma s_cube_le : (P.s : ℝ) ^ 3 ≤ P.k :=
  (pow_le_pow_right₀ P.one_le_s (by decide : 3 ≤ (10 : ℕ))).trans P.klim

lemma headroom : 100 * (P.s : ℝ) ^ 2 ≤ P.eps * P.k := by
  have hp := P.epos
  linear_combination (P.s : ℝ) ^ 2 * ((by norm_num : (100 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
    + P.eps * s_cube_le P

lemma hundred_le_eps_mul_k : 100 ≤ P.eps * P.k :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ P.one_le_s)).trans (headroom P)

lemma k_le_T {T : ℕ} (h : P.k ^ 2 ≤ T) : P.k ≤ T :=
  (Nat.le_self_pow (by decide) P.k).trans h

lemma T_pos {T : ℕ} (h : P.k ^ 2 ≤ T) : 0 < T :=
  (Nat.cast_pos.mp (k_pos P)).trans_le (k_le_T P h)

lemma rough_product : 3 * (P.s ^ 2 * (P.k + 1)) + 3 ≤ P.k ^ 2 := by
  have h : 100 * (P.s : ℝ) ^ 2 ≤ P.k :=
    (headroom P).trans (mul_le_of_le_one_left (by positivity) ((eps_le_half P).trans (by norm_num)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ 3 * ((P.k / 100 : ℝ) * (2 * P.k)) + 3 := by
      gcongr
      · exact (le_div_iff₀' (by norm_num)).mpr h
      · linarith only [P.one_le_k]
    _ ≤ _ := by nlinarith only [ten_le_k P, sq_nonneg ((P.k : ℝ) - 10)]

lemma sum_powIdx : ∑ x : Fin P.E, powIdx x ≤ P.s ^ 2 := by
  calc
    _ ≤ ∑ _x : Fin P.E, P.s :=
      Finset.sum_le_sum (fun x _ => (powIdx_le x).trans P.E_le)
    _ = P.E * P.s := by simp
    _ ≤ P.s ^ 2 := by rw [sq]; gcongr; exact P.E_le

lemma axis_le : Fintype.card P.Axis ≤ P.k ^ 2 := by
  simp only [Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  refine le_trans ?_ (rough_product P)
  gcongr
  · exact P.E_le.trans (Nat.le_self_pow (by decide) _)
  · norm_num

variable {P} (c : P.Code)

/-- Number of digits assigned to a factor. -/
def len (ℓ : Fin 3) (x : Fin P.E) : ℕ :=
  (c ℓ x).val + 1

lemma len_le (ℓ) (x) : len c ℓ x ≤ P.k + 1 := (c ℓ x).isLt

/-- Coordinate for each of its digits (`none` is used for the base). -/
def coord (ℓ) (x) (j : Fin (len c ℓ x)) : P.Axis :=
  some (ℓ, x, Fin.castLE (len_le c ℓ x) j)

/-- The form for this code. -/
def digitForm : Form P.Axis P.E where
  g ℓ x := Digits.poly none (coord c ℓ x)
  n := len c
  K := Finset.univ.sup' Finset.univ_nonempty (fun ℓ => ∑ x, powIdx x * len c ℓ x)
  deg _ _ := Digits.degree _ _
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * len c i x) (Finset.mem_univ ℓ)

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma norm_g (ℓ) (x) :
    ‖(digitForm c).g ℓ x‖ ≤ Real.exp ((digitForm c).n ℓ x) :=
  (Digits.norm_le _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma K_eq : ∃ ℓ, (digitForm c).K = (digitForm c).k ℓ := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ((digitForm c).k)
  exact ⟨ℓ, h⟩

lemma K_rough : (digitForm c).K + 3 ≤ P.k ^ 2 := by
  obtain ⟨ℓ, he⟩ := K_eq c
  rw [he]
  refine le_trans (Nat.add_le_add_right ?_ 3) (rough_product P)
  calc
    _ ≤ ∑ x : Fin P.E, powIdx x * (P.k + 1) :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (len_le c ℓ x))
    _ ≤ P.s ^ 2 * (P.k + 1) := by rw [← Finset.sum_mul]; gcongr; exact sum_powIdx P
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end OAI.NumberTheory.ABC.Rational.Probes
