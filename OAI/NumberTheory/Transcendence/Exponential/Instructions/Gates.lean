module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.MatrixApprox.Taylor
public import OAI.NumberTheory.Transcendence.Shared.JetMat
import Mathlib.Data.Nat.Choose.Vandermonde
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Ported
public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords
public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel

section
-- merged from OAI.NumberTheory.Transcendence.Exponential.Instructions.KernelHeight

/-!
# Height of the exponential kernel

The factorial denominator costs about `3 P log P`. All other costs are linear
in `P`, with constants allowed to depend on the fixed geometry and frequencies.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith Emb
open Real (exp log)

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

/-- A common height budget for inverse factorials. -/
theorem Arith.Emb.Budget.exists_factorial (D : ℕ) :
    ∃ f : Emb F → ℝ, Budget f (D * log D) ∧
      ∀ v : Emb F, ∀ k ≤ D, v.abv (k.factorial : F)⁻¹ ≤ exp (f v) := by
  have ha : 0 ≤ D * log D := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have hb (v : Emb F) (n : ℕ) (hn : n ≤ D.factorial) :
      v.abv n ≤ exp (v.arch (D * log D)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hn.trans (Nat.factorial_le_pow D))
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) (Real.le_exp_log _) _)
  refine ⟨_, (Arith.Emb.budget_arch ha).sub_log (fun v => hb v D.factorial le_rfl), ?_⟩
  intro v k hk
  obtain ⟨n,hn⟩ := Nat.factorial_dvd_factorial hk
  have hle : n ≤ D.factorial := Nat.le_of_dvd D.factorial_pos (by rw [hn]; simp)
  have hd : (D.factorial : F) ≠ 0 := by exact_mod_cast D.factorial_ne_zero
  rw [show (k.factorial : F)⁻¹ = n / (D.factorial : F) by
    field_simp [Nat.factorial_ne_zero]
    rw [hn,Nat.cast_mul]]
  exact v.abv_div_le (hb v n hle) _

namespace Exponential.Instructions.Kernel

open MatrixApprox

variable {K W : Type*} [Finite K] [Finite W]

theorem height_bound (u : K → ℕ) (w : W → F) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatHeight (C * P + 3 * P * log P) (fun x => raw u P (w x)) := by
  let z (x : K × K) := (shift u x.1 x.2 : F)⁻¹
  let y (x : W × K × K) := -(shift u x.2.1 x.2.2 : F) * w x.1
  refine ⟨11 + 3 * (affineHeight z + affineHeight y + log 3), fun P hP => ?_⟩
  let D := 3 * P
  obtain ⟨f, hf, hfac⟩ := Budget.exists_factorial (F := F) D
  have hb := (Budget.logsAff (Set.finite_range z)).const_mul (Nat.cast_nonneg D)
  have ht := (Budget.logsAff (Set.finite_range y)).const_mul (Nat.cast_nonneg D)
  have hd := Arith.Emb.budget_arch (K := F) (Nat.cast_nonneg D)
  have hg := (hd.add hb).add (hd.add (ht.add hf))
  refine ⟨_, ((Arith.Emb.budget_arch (Nat.cast_nonneg P)).add
    ((Arith.Emb.budget_arch (by positivity : 0 ≤ 4*(P : ℝ))).add hg)).mono ?_, ?_⟩
  · have : 0 < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [show (D : ℝ) = 3*P from by simp [D], Real.log_mul (by norm_num) this.ne']
    exact le_of_eq (by ring)
  have he (r : ℝ) : r ≤ exp r := by linarith [Real.add_one_le_exp r]
  intro v x i j
  simp only [raw, base, entry, trunc, Matrix.of_apply]
  apply v.abv_sum_le_of_card
  · rw [Finset.card_univ,Fintype.card_fin]
    exact he _
  intro t _
  apply v.abv_mul_le
  · apply v.abv_intCast_le
    rw [← Complex.norm_intCast]
    exact pascalInv_small P i.1 t
  have hle : P + t.val + j.1.val + 1 ≤ D := by unfold D; omega
  apply v.abv_mul_le
  · apply v.abv_mul_le
    · rw [← Int.cast_natCast]
      apply v.abv_intCast_le
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (by exact_mod_cast (Nat.le_of_succ_le hle)))
    · exact (v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range z) (i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
          (v.logsAff_nonneg (Set.finite_range z))))
  · apply v.abv_sum_le_of_card
    · rw [Finset.card_range]
      exact (Nat.cast_le.mpr hle).trans (he _)
    intro k hk
    have hk' := (Finset.mem_range.mp hk).le.trans hle
    rw [div_eq_mul_inv]
    exact v.abv_mul_le
      ((v.abv_pow_le (v.abv_le_exp_logsAff (Set.finite_range y) (x,i.2,j.2)) _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk')
          (v.logsAff_nonneg (Set.finite_range y)))))
      (hfac v k hk')

end Exponential.Instructions.Kernel

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Exponential.Instructions.Scales

/-!
# Parameters for compiling column instructions

Choose the jet size `P` depending on the arithmetic height scale `D` (after
fixing all board data, exponent, and possible weights). The key estimates are:

* `P` dominates the log precision `D^0.99` guaranteed for the columns at
  the reference place;
* `P log P` is comparable to `D`, controlling the arithmetic kernel height,
  and ensuring a low-rank approximation with log precision a large multiple
  of `D` at all places fixing `β`.

All other incurred costs are low order or made small against the main
parameters by choices at the board stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions

open Probe MatrixApprox
open Real (exp log)

def delta (B : Board) : ℝ := ((B.b : ℝ)^500)⁻¹
def cap (B : Board) : ℝ := (B.s : ℝ)^2
def rate (B : Board) : ℝ := (B.s : ℝ)^3000000
def bandwidth (B : Board) : ℝ := (B.b : ℝ)^3000

def fee (D : ℝ) : ℝ := D ^ (0.0001 : ℝ)
def prec (D : ℝ) : ℝ := D ^ (0.99 : ℝ)
def share (B : Board) (D : ℝ) : ℝ := prec D / (2 * cap B)
def tiny (B : Board) (D : ℝ) : ℝ := D / (B.b : ℝ)^600

/-- Fixed positions of A columns in each slot. -/
def anchor (B : Board) (k : B.Slot) : ℕ := k.val * B.stride

structure Large (B : Board) : Prop extends B.Valid where
  s_large : (10000 : ℝ) ≤ B.s

structure Ready (B : Board) (β : qbar) (w : ℕ) (D : ℝ) (P : ℕ) : Prop extends Large B where
  D_one : 1 ≤ D
  P_two : 2 ≤ P
  prec_P : 2 * prec D ≤ P
  prec_lower : 2 * D ^ (0.9 : ℝ) ≤ prec D
  fee_lower : D ^ (0.00001 : ℝ) + log P + log B.L + 5 ≤ fee D
  fee_share : fee D ≤ delta B * share B D
  fee_tiny : fee D ≤ tiny B D
  flat_bound (k) (n : ℕ) : n ≤ B.ib →
    ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D
  kernel_height : MatHeight (10 * D)
    (fun a : Fin (w+1) => Kernel.raw (anchor B) P (β * a.val))
  kernel_approx {a : ℕ} : a ≤ w →
    let z := (β : ℂ) * a
    let κ := Kernel.raw (anchor B) P z
    MatSmall D κ ∧
    Near (10 * rate B * P) (-(4 * rate B * D))
      (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0)

variable {B : Board}

theorem bs_one : (1 : ℝ) ≤ B.s := by exact_mod_cast (NeZero.one_le : 1 ≤ B.s)
theorem bb_one : (1 : ℝ) ≤ B.b := by exact_mod_cast (NeZero.one_le : 1 ≤ B.b)
theorem bs_pos : 0 < (B.s : ℝ) := one_pos.trans_le bs_one
theorem bb_pos : 0 < (B.b : ℝ) := one_pos.trans_le bb_one
theorem rate_one : 1 ≤ rate B := one_le_pow₀ bs_one
theorem rate_pos : 0 < rate B := lt_of_lt_of_le one_pos rate_one
theorem cap_one : 1 ≤ cap B := one_le_pow₀ bs_one
theorem cap_pos : 0 < cap B := lt_of_lt_of_le one_pos cap_one
theorem delta_pos : 0 < delta B := inv_pos.mpr (pow_pos bb_pos _)
theorem bandwidth_pos : 0 < bandwidth B := pow_pos bb_pos _
theorem delta_le : delta B ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ bb_one)

namespace Large
variable (h : Large B)
include h

theorem L_b : (B.L : ℝ) ≤ B.b := by
  exact_mod_cast h.L_eq.le.trans h.b_low

theorem rate_sq : rate B ^ 2 ≤ B.L := by
  rw [rate, ← pow_mul, h.L_eq, Nat.cast_pow]
  exact pow_le_pow_right₀ bs_one (by decide)

theorem rate_b : rate B ≤ B.b :=
  (le_self_pow₀ rate_one (by decide : 2 ≠ 0)).trans (h.rate_sq.trans h.L_b)

theorem s_b : (B.s : ℝ) ≤ B.b :=
  (le_self_pow₀ bs_one (by decide : 3000000 ≠ 0)).trans h.rate_b

theorem b_large : (10000 : ℝ) ≤ B.b := h.s_large.trans h.s_b

set_option exponentiation.threshold 1001 in
theorem far : Kernel.Far (anchor B) := by
  have he : exp 20 ≤ (3 : ℝ)^20 := by
    rw [← mul_one (20 : ℝ), ← Nat.cast_ofNat, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hb : exp 20 + 1 ≤ B.stride :=
    (add_le_add_left he 1).trans (by
      exact_mod_cast (show 3^20 + 1 ≤ 10^1000 by decide).trans h.stride_low)
  have step (k l : B.Slot) (hk : k < l) :
      (anchor B k : ℝ) + B.stride ≤ anchor B l := by
    unfold anchor
    exact_mod_cast (Nat.succ_mul k.val B.stride).symm.le.trans
      (Nat.mul_le_mul_right B.stride (Fin.mk_lt_mk.mp hk))
  intro k l hkl
  unfold Kernel.shift
  push_cast
  rcases lt_or_gt_of_ne hkl with hk | hk
  · exact le_trans (by linarith [step _ _ hk]) (neg_le_abs _)
  · exact le_trans (by linarith [step _ _ hk]) (le_abs_self _)

end Large

open Filter

private def jetOrder (D : ℝ) : ℕ := ⌈D / log D⌉₊

private theorem log_small {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * log D ≤ D ^ r := by
  filter_upwards [eventually_ge_atTop 0,
    ((isLittleO_log_rpow_atTop hr).const_mul_left c).eventuallyLE] with D hD h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hD r), Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem pow_small {r s : ℝ} (h : r < s) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * D ^ r ≤ D ^ s := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop c)]
      with D hD h
  rw [Real.rpow_sub hD] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hD r)).mp h

private theorem jetOrder_bound (c : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      2 ≤ P ∧ 2 * prec D ≤ P ∧ (P : ℝ) ≤ D ∧ c * P ≤ D ∧
        D ≤ 2 * P * log P ∧ P * log P ≤ 2 * D := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*c)),
    log_small (show (0:ℝ) < 1 - 0.99 by norm_num) 2]
    with D hD hL hc hlog
  have dp : 0 < D := one_pos.trans_le hD
  have lp : 0 < log D := by linarith
  let P := jetOrder D
  have h1 : 1 ≤ prec D := Real.one_le_rpow hD (by norm_num)
  have h2 : D ≤ P * log D := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have hp : 2 * prec D ≤ P := by
    rw [Real.rpow_sub dp, Real.rpow_one, ← prec, le_div_iff₀ (by linarith)] at hlog
    exact le_of_mul_le_mul_right (by linarith) lp
  have hP : (2:ℝ) ≤ P := by linarith
  have pp : 0 < (P:ℝ) := by linarith
  have hu : P * log D ≤ 2 * D := by
    have : (P:ℝ) - 1 ≤ D / log D :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg dp.le lp.le)).le
    rw [le_div_iff₀ lp] at this
    linarith [Real.log_le_self dp.le]
  have hPD : (P:ℝ) ≤ D := by linarith [mul_le_mul_of_nonneg_left hL pp.le]
  refine ⟨by exact_mod_cast hP, hp, hPD, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc pp.le]
  · have hh : prec D ≤ P := by linarith
    have hl := Real.log_le_log (by linarith) hh
    rw [prec, Real.log_rpow dp] at hl
    have : log D ≤ 2 * log P := by linarith
    linarith [mul_le_mul_of_nonneg_left this pp.le]
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_log pp hPD) pp.le).trans hu

private theorem approx_ev (h : Large B) (z : ℂ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      let κ := Kernel.raw (anchor B) P z
      MatSmall D κ ∧
      Near (10 * rate B * P) (-(4 * rate B * D))
        (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0) := by
  obtain ⟨c, hc⟩ := Kernel.analytic_bounds h.far z
  filter_upwards [eventually_ge_atTop 0, jetOrder_bound c] with D hD hP
  obtain ⟨hp, _, _, hcp, hl, -⟩ := hP
  let N : ℕ := 10 * B.s^3000000 * jetOrder D
  have he : (N : ℝ) = 10 * rate B * jetOrder D := by simp [N, rate]
  refine ⟨(hc _ hp).1.mono hcp, ((hc _ hp).2 N).mono he.le ?_⟩
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (rate_one (B := B)) hD,
    mul_le_mul_of_nonneg_left hl (rate_pos (B := B)).le]

private theorem fee_ev (B : Board) :
    ∀ᶠ D : ℝ in atTop,
      D ^ (0.00001 : ℝ) + log D + log B.L + 5 ≤ fee D ∧
      fee D ≤ delta B * share B D ∧
      fee D ≤ tiny B D := by
  filter_upwards [
    pow_small (show (0.00001 : ℝ) < 0.0001 by norm_num) 3,
    log_small (show 0 < (0.0001 : ℝ) by norm_num) 3,
    (tendsto_rpow_atTop (show 0 < (0.0001 : ℝ) by norm_num)).eventually
      (eventually_ge_atTop (3 * (log B.L + 5))),
    pow_small (show (0.0001 : ℝ) < 0.99 by norm_num) (2 * cap B / delta B),
    pow_small (show (0.0001 : ℝ) < 1 by norm_num) ((B.b : ℝ)^600)]
    with D h1 h2 h3 h4 h5
  unfold fee share prec tiny
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) cap_pos)]
    rw [div_mul_eq_mul_div, div_le_iff₀ delta_pos] at h4
    linarith
  · rw [le_div_iff₀ (pow_pos bb_pos _), mul_comm]
    rwa [Real.rpow_one] at h5

theorem Large.ready (h : Large B) (β : qbar) (w : ℕ) :
    ∀ᶠ D in atTop, ∃ P, Ready B β w D P := by
  obtain ⟨c, hc⟩ := Kernel.height_bound (anchor B) (fun a : Fin (w+1) => β * a.val)
  have hf : ∀ᶠ D in atTop, ∀ k n, n ≤ B.ib →
      ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D :=
    eventually_all.mpr fun k =>
      (eventually_all_finite (Set.finite_Iic B.ib)).mpr fun n _ =>
        (tendsto_id.atTop_div_const (pow_pos bb_pos 600)).eventually (eventually_ge_atTop _)
  have ha := eventually_all.mpr fun a : Fin (w+1) => approx_ev h ((β : ℂ) * a.val)
  filter_upwards [eventually_ge_atTop 1, jetOrder_bound c,
    pow_small (show (0.9 : ℝ) < 0.99 by norm_num) 2, fee_ev B, hf, ha]
    with D hD hj he hfee hflat happ
  obtain ⟨hp, hP, hPD, hcp, _, hu⟩ := hj
  refine ⟨jetOrder D, h, hD, hp, hP, he, ?_, hfee.2.1, hfee.2.2, hflat,
    (hc _ hp).mono ?_, fun {a} ha => happ ⟨a, Nat.lt_succ_of_le ha⟩⟩
  · have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hPD
    linarith only [hl, hfee.1]
  · linarith

namespace Large
variable (h : Large B)
include h

theorem log_slot : logCard B.Slot ≤ B.b := by
  rw [logCard, Nat.card_fin]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans h.L_b

theorem delta_col : delta B * B.c = 1 := by
  rw [delta, h.c_eq, Nat.cast_pow, inv_mul_cancel₀ (pow_pos bb_pos _).ne']

theorem port_col :
    logCard B.Slot + (B.b : ℝ)^2000 ≤ delta B * bandwidth B := by
  have h₁ := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 2000 ≠ 0))
  calc
    _ ≤ (B.b : ℝ) ^ 2000 * B.b := by nlinarith [h.b_large, pow_pos (bb_pos (B := B)) 2000]
    _ ≤ (B.b : ℝ) ^ 2500 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ = _ := by
      rw [delta, bandwidth, eq_inv_mul_iff_mul_eq₀ (pow_pos bb_pos _).ne', ← pow_add]

theorem rank_col : rate B / (B.b : ℝ)^600 ≤ delta B := by
  rw [delta, ← one_div, div_le_div_iff₀ (pow_pos bb_pos _) (pow_pos bb_pos _), one_mul]
  calc
    _ ≤ (B.b : ℝ) * B.b^500 :=
      mul_le_mul_of_nonneg_right h.rate_b (pow_pos bb_pos _).le
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ bb_one (by decide)

theorem Nlower : 2 * (B.b : ℝ)^10599 ≤ B.N := by
  have hN := h.N_low
  rw [h.c_eq, h.r_eq] at hN
  push_cast at hN
  rwa [mul_assoc 2, ← pow_add, mul_assoc 2, ← pow_add] at hN

theorem port_last :
    cap B * bandwidth B ≤ √B.N / (B.s : ℝ)^30 := by
  rw [le_div_iff₀ (pow_pos bs_pos _)]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ((B.b : ℝ)^2 * B.b^3000 * B.b^30)^2 := by
      unfold cap bandwidth
      gcongr <;> exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower

theorem memory_last :
    logCard B.Slot + B.r * (B.b : ℝ)^200 ≤ B.N / (B.s : ℝ)^30 := by
  rw [h.r_eq, le_div_iff₀ (pow_pos bs_pos _)]
  push_cast
  rw [mul_assoc 2, ← pow_add]
  calc
    _ ≤ (B.b : ℝ)^10201 * B.b^30 := by
      gcongr
      · have hb := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 10200 ≠ 0))
        rw [show 10000 + 200 = 10200 by rfl]
        linarith [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ B.b by linarith [h.b_large])
          (pow_pos (bb_pos (B := B)) 10200).le]
      · exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by rw [← pow_add]; exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower

theorem margin : cap B + 20 + (B.s : ℝ)^2000000 ≤ rate B := by
  have h₁ := le_self_pow₀ (bs_one (B := B)) (by decide : 2000000 ≠ 0)
  have h₂ : cap B ≤ (B.s : ℝ)^2000000 := pow_le_pow_right₀ bs_one (by decide)
  have h₃ := mul_le_mul_of_nonneg_left h.s_large (pow_pos (bs_pos (B := B)) 2000000).le
  apply le_trans _ (show (B.s : ℝ)^2000001 ≤ rate B from pow_le_pow_right₀ bs_one (by decide))
  linarith [h.s_large]

theorem cap_extra : cap B + 20 ≤ (B.s : ℝ)^200 := by
  have h₁ := mul_le_mul_of_nonneg_left h.s_large (cap_pos (B := B)).le
  apply le_trans _ (show (B.s : ℝ)^3 ≤ (B.s : ℝ)^200 from pow_le_pow_right₀ bs_one (by decide))
  rw [pow_succ, ← cap]
  linarith [cap_one (B := B)]

end Large

namespace Ready
variable {β : qbar} {w P : ℕ} {D : ℝ} (h : Ready B β w D P)
include h

theorem Dpos : 0 < D := one_pos.trans_le h.D_one
theorem rate_mul : D ≤ rate B * D := le_mul_of_one_le_left h.Dpos.le rate_one
theorem tiny_pos : 0 < tiny B D := div_pos h.Dpos (pow_pos bb_pos _)
theorem tiny_D : tiny B D ≤ D := div_le_self h.Dpos.le (one_le_pow₀ bb_one)

theorem fee_D : fee D ≤ D := h.fee_tiny.trans h.tiny_D
theorem fee_one : 1 ≤ fee D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_one : 1 ≤ prec D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_D : prec D ≤ D := by
  nth_rw 2 [← Real.rpow_one D]
  exact Real.rpow_le_rpow_of_exponent_le h.D_one (by norm_num)

theorem share_pos : 0 < share B D :=
  div_pos (one_pos.trans_le h.prec_one) (mul_pos (by norm_num) cap_pos)

/-- Main room for column costs. -/
theorem room :
    (B.b + 1000) * tiny B D ≤ delta B * D := by
  calc
    _ ≤ (B.b : ℝ)^100 * tiny B D := by
      refine mul_le_mul_of_nonneg_right ?_ h.tiny_pos.le
      exact le_trans (by nlinarith [h.b_large])
        (pow_le_pow_right₀ bb_one (by decide : 2 ≤ 100))
    _ = _ := by
      rw [tiny, delta, show 600 = 100 + 500 by rfl, pow_add,
          mul_comm (_ ^ 100) (_ ^ 500), ← div_div, mul_div_cancel₀ _ (pow_pos bb_pos _).ne',
          inv_mul_eq_div]

theorem room' : 1000 * tiny B D ≤ delta B * D :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bb_pos.le) h.tiny_pos.le).trans h.room

theorem tiny_D' : 1000 * tiny B D ≤ D :=
  h.room'.trans (mul_le_of_le_one_left h.Dpos.le delta_le)

end Ready

end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end

end

/-!
# Column compiler: the model and gate invariant

We work with one `Model`: column input data satisfying the hypotheses,
scales fixed. Enlarge the column state space by jet and slot registers.
The model's gauges implement column basis changes at a given island,
multiplexed on the slot.

We carry one invariant through compilation. `Runs` asserts existence of an
arithmetic gate for one of the rails, realizing a phase instruction at the
reference embedding, admitting clean approximations at saving places. It has:

* initial and final gauges;
* an additive charge (pays for rank, precision loss, height, and port).

This invariant composes by matrix multiplication.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions

open Probe MatrixApprox
open Real (exp log)

open Braid

structure Model (B : Board) where
  β : qbar
  w : ℕ
  D : ℝ
  P : ℕ
  h : Ready B β w D P
  C : Columns B
  valid : C.Valid β w D
  pad : B.Pad
  κ : (ZMod B.n)ˣ
  basis : C.Basis
  uniform : B.Reference pad
  basis_small : basis.Small (tiny B D)
  col_ref : ∀ i k c x, Near C.rankBudget (-prec D)
    (C.express β basis i k ((C.raw i k c x).map (fun a => (a : ℂ))))
    (C.ideal pad κ i k c x)

set_option synthInstance.maxSize 512

namespace Model
variable {B : Board} (M : Model B)

abbrev J := Kernel.Jet B.Slot M.P
abbrev State := M.C.S × M.J
abbrev Mark := M.C.Labels × M.J

instance nz_P : NeZero M.P := ⟨ne_of_gt (lt_of_lt_of_le (by decide) M.h.P_two)⟩

abbrev Aux := B.Slot × M.C.Aux
abbrev Spine := Fin M.P × M.C.Spine
abbrev PortMark := B.Sig × M.Aux × M.Spine

def shuffle : M.Mark ≃ M.PortMark where
  toFun
    | ((s,a,z),j,k) => (s,(k,a),j,z)
  invFun
    | (s,(k,a),j,z) => ((s,a,z),j,k)
  left_inv _ := rfl
  right_inv _ := rfl

def relabel (A : Matrix M.Mark M.Mark ℂ) : Matrix M.PortMark M.PortMark ℂ :=
  Matrix.reindex M.shuffle M.shuffle A

theorem relabel_mul (A C : Matrix M.Mark M.Mark ℂ) :
    M.relabel (A * C) = M.relabel A * M.relabel C := by
  exact MatrixApprox.reindex_mul M.shuffle M.shuffle M.shuffle A C

theorem relabel_one : M.relabel 1 = 1 := MatrixApprox.reindex_one _

abbrev Register (B : Board) := (i : B.Island) → B.Reads i

/-- Visible probes at reference embedding, per state. -/
def visible (m : M.Mark) : Register B :=
  fun i => B.reads M.pad i m.2.2 m.1.1

/-- Blockwise gauge, weighting according to slot, at island number `n`. -/
def gauge (G : M.C.Basis) (n : ℕ) : Coord M.Mark M.State ℂ :=
  Coord.blockDiagonal (fun j : M.J => M.C.gauge M.β G (anchor B j.2 + n))

def refEmb : qbar →+* ℂ := qbar.val.toRingHom

/-- Arithmetic gate in gauged coordinates. -/
def transform (e : qbar →+* ℂ) (G : M.C.Basis) (m n : ℕ)
    (A : Matrix M.State M.State qbar) : Matrix M.Mark M.Mark ℂ :=
  (M.gauge G n).change (M.gauge G m) (A.map e)

theorem transform_mul (e : qbar →+* ℂ) (G : M.C.Basis) (m n p : ℕ)
    (A C : Matrix M.State M.State qbar) :
    M.transform e G m p (A * C) = M.transform e G n p A * M.transform e G m n C := by
  unfold transform
  rw [Matrix.map_mul]
  exact Coord.change_mul ..

theorem transform_one (e : qbar →+* ℂ) (G : M.C.Basis) (m : ℕ) :
    M.transform e G m m 1 = 1 := by
  rw [transform, Matrix.map_one, Coord.change_one] <;> simp

structure Save where
  emb : qbar →+* ℂ
  basis : M.C.Basis
  pad : B.Pad
  fix : emb M.β = M.β
  small : basis.Small (tiny B M.D)
  raw_small : ∀ i k c x,
    MatSmall (tiny B M.D) ((M.C.raw i k c x).map emb)
  col : ∀ i k c, ∃ clean : B.Arg i → Matrix M.C.Labels M.C.Labels ℂ,
    Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
    ∀ x, Near M.C.rankBudget (-((B.b : ℝ)^1000 * M.D))
      (M.C.express M.β basis i k ((M.C.raw i k c x).map emb))
      (clean x)

inductive Mode
  | front | back

variable {X : Type}

def allBack (pad : B.Pad) (z : B.Sig) (i : Fin B.ib) (k : B.Slot) :=
  B.reads pad (some i) k z

def Ports (pad : B.Pad) (mode : Mode) (b : ℝ)
    (clean : X → Matrix M.Mark M.Mark ℂ) : Prop :=
  match mode with
  | .front => Ported Prod.fst (B.reads pad none) b (fun x => M.relabel (clean x))
  | .back => Ported (fun _ => ()) (fun _ => allBack pad) b (fun x => M.relabel (clean x))

def rank : ℝ := Fintype.card M.State / rate B
def macroCost (c : ℝ) : ℝ := c * M.D - fee M.D
def refCost (c : ℝ) : ℝ := c * share B M.D - fee M.D

def diag (f : Register B → ℂ) : Matrix M.Mark M.Mark ℂ :=
  Matrix.diagonal (fun m => f (M.visible m))

def Runs (mode : Mode) (m n : ℕ) (f : X → Register B → ℂ) (c : ℝ) : Prop :=
  (∀ x, MatSmall (M.refCost c) (M.diag (f x))) ∧
  ∃ A : X → Matrix M.State M.State qbar,
    MatHeight (M.macroCost c) A ∧
    (∀ x, Near (c * M.rank) (M.refCost c - prec M.D)
      (M.transform refEmb M.basis m n (A x)) (M.diag (f x))) ∧
    ∀ s : M.Save,
      (∀ x, MatSmall (M.macroCost c) (M.transform s.emb s.basis m n (A x))) ∧
      ∃ clean : X → Matrix M.Mark M.Mark ℂ,
        M.Ports s.pad mode (c * bandwidth B) clean ∧
        ∀ x, Near (c * M.rank) (M.macroCost c - rate B * M.D)
          (M.transform s.emb s.basis m n (A x)) (clean x)

theorem rank_pos : 0 < M.rank :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) rate_pos

theorem refCost_mono : Monotone M.refCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.share_pos.le) _

theorem macroCost_mono : Monotone M.macroCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.Dpos.le) _

theorem ref_delta : 0 ≤ M.refCost (delta B) :=
  sub_nonneg.mpr M.h.fee_share

theorem macro_delta : 100 * tiny B M.D ≤ M.macroCost (delta B) := by
  unfold macroCost
  linarith [M.h.fee_tiny, M.h.room', M.h.tiny_pos]

theorem macro_delta_nonneg : 0 ≤ M.macroCost (delta B) :=
  (mul_nonneg (by norm_num) M.h.tiny_pos.le).trans M.macro_delta

theorem log_state :
    log (Fintype.card M.State) + 5 ≤ fee M.D := by
  rw [← Nat.card_eq_fintype_card, ← logCard, logCard_prod, logCard_prod]
  have hs := M.valid.size
  unfold logCard at *
  rw [Nat.card_fin, Nat.card_fin]
  linarith [M.h.fee_lower]

theorem log_mark : log (Fintype.card M.Mark) + 5 ≤ fee M.D := by
  rw [(M.gauge M.basis 0).card]
  exact M.log_state

theorem log_S : log (Fintype.card M.C.S) ≤ fee M.D := by
  have he : (Fintype.card M.C.S : ℝ) ≤ Fintype.card M.State := by
    rw [Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_right _ Fintype.card_pos
  exact (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) he).trans
    (by linarith [M.log_state])

theorem diag_mul (f g : Register B → ℂ) :
    M.diag (f * g) = M.diag f * M.diag g :=
  (Matrix.diagonal_mul_diagonal _ _).symm

theorem diag_one : M.diag 1 = 1 := Matrix.diagonal_one

variable {M} {mode : Mode}

namespace Ports
variable {pad : B.Pad} {a b : ℝ}
  {A C : X → Matrix M.Mark M.Mark ℂ}

theorem mono (h : M.Ports pad mode a A) (he : a ≤ b) : M.Ports pad mode b A := by
  cases mode <;> simp only [Model.Ports] at * <;> exact Ported.mono h he

theorem mul (h : M.Ports pad mode a A) (h' : M.Ports pad mode b C) :
    M.Ports pad mode (a + b) (fun x => A x * C x) := by
  cases mode <;> simp only [Model.Ports, relabel_mul] <;> exact Ported.mul h h'

theorem one : M.Ports pad mode 0 (fun _ : X => 1) := by
  cases mode <;> simp only [Model.Ports, relabel_one] <;> exact Ported.one

end Ports

namespace Runs
variable {m n p : ℕ} {a b : ℝ} {f g : X → Register B → ℂ}

theorem mono (h : M.Runs mode m n f a) (he : a ≤ b) : M.Runs mode m n f b := by
  have hr := mul_le_mul_of_nonneg_right he M.rank_pos.le
  have hs := M.macroCost_mono he
  have ht := M.refCost_mono he
  obtain ⟨hd,A,ha,href,hsv⟩ := h
  refine ⟨fun x => (hd x).mono ht, A, ha.mono hs,
    fun x => (href x).mono hr (sub_le_sub_right ht _), fun s => ?_⟩
  obtain ⟨hc,C,hp,h⟩ := hsv s
  exact ⟨fun x => (hc x).mono hs, C,
    hp.mono (mul_le_mul_of_nonneg_right he bandwidth_pos.le),
    fun x => (h x).mono hr (sub_le_sub_right hs _)⟩

theorem mul (h : M.Runs mode n p f a) (h' : M.Runs mode m n g b) :
    M.Runs mode m p (f * g) (a + b) := by
  obtain ⟨hd,A,ha,hr,hs⟩ := h
  obtain ⟨hd',C,ha',hr',hs'⟩ := h'
  refine ⟨fun x => ?_, fun x => A x * C x, (ha.mul ha').mono ?_, fun x => ?_, fun s => ?_⟩
  · rw [Pi.mul_apply, diag_mul]
    exact ((hd x).mul (hd' x)).mono (by unfold refCost; linarith only [M.log_mark])
  · unfold macroCost
    linarith only [M.log_state]
  · beta_reduce
    rw [add_mul, M.transform_mul _ _ _ n, Pi.mul_apply, diag_mul]
    refine ((hr x).symm.mul_precision (hr' x).symm (hd x) (hd' x)
      (zero_le_one.trans M.h.prec_one)).symm.mono le_rfl ?_
    unfold refCost
    linarith only [M.log_mark]
  · obtain ⟨hc,U,hp,h⟩ := hs s
    obtain ⟨hc',V,hp',h'⟩ := hs' s
    simp only [add_mul, M.transform_mul _ _ _ n]
    refine ⟨fun x => ((hc x).mul (hc' x)).mono ?_, _, hp.mul hp',
      fun x => ((h x).mul_precision (h' x) (hc x) (hc' x)
        (mul_nonneg rate_pos.le M.h.Dpos.le)).mono le_rfl ?_⟩
    all_goals unfold macroCost; linarith only [M.log_mark]

theorem one : M.Runs mode m m (1 : X → Register B → ℂ) (delta B) := by
  have hr := mul_nonneg (delta_pos (B := B)).le M.rank_pos.le
  refine ⟨fun x => ?_, fun _ => 1, MatHeight.one.mono M.macro_delta_nonneg,
    fun x => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, diag_one]
    exact MatSmall.one.mono M.ref_delta
  · simp only [transform_one, Pi.one_apply, diag_one]
    exact (Near.refl ..).mono hr le_rfl
  · simp only [transform_one]
    exact ⟨fun _ => MatSmall.one.mono M.macro_delta_nonneg,
      _, Ports.one.mono (mul_nonneg delta_pos.le bandwidth_pos.le),
      fun _ => (Near.refl ..).mono hr le_rfl⟩

theorem prod {ι : Type} {f : ι → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode m m (f i) a) (t : Finset ι) :
    M.Runs mode m m (∏ i ∈ t, f i) (t.card * a + delta B) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        zero_add] using (one (X := X) (M := M) (mode := mode) (m := m))
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm _ a, add_assoc]
    exact (h i).mul ih

theorem chain {f : Fin n → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode i.val (i.val + 1) (f i) a) :
    M.Runs mode 0 n (∏ i, f i) (n * a + delta B) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul, zero_add]
    exact one
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, Nat.cast_succ, add_mul, one_mul,
        add_comm _ a, add_assoc]
    exact (h (Fin.last n)).mul (ih fun i => h i.castSucc)

end Runs

variable (M)

theorem flat_small (k : B.Slot) {n : ℕ} (hn : n ≤ B.ib) :
    (flat M.β M.C.wt (anchor B k + n)).Small (tiny B M.D) := by
  let x := anchor B k + n
  let f (i : M.C.S) := (Complex.exp (M.β : ℂ) ^ x) ^ (M.C.wt i)
  have he (i : M.C.S) :
      ‖f i‖ = exp ((M.β : ℂ).re * x * M.C.wt i) := by
    rw [mul_comm _ (M.C.wt i : ℝ), mul_comm _ (x : ℝ), Real.exp_nat_mul, Real.exp_nat_mul]
    simp [f, Complex.norm_exp]
  have h (i : M.C.S) : |(M.β : ℂ).re * x * M.C.wt i| ≤ tiny B M.D := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ M.C.wt i by positivity)]
    refine le_trans ?_ (M.h.flat_bound k n hn)
    gcongr
    · exact Complex.abs_re_le_norm _
    · exact M.valid.wt_le i
  constructor
  · exact MatSmall.diagonal (f := f) fun i => by
      rw [he]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h i))
  · exact MatSmall.diagonal (f := fun i => (f i)⁻¹) fun i => by
      rw [norm_inv, he, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (h i))

theorem gauge_small {G : M.C.Basis} (h : G.Small (tiny B M.D)) {n : ℕ} (hn : n ≤ B.ib) :
    (M.gauge G n).Small (3 * tiny B M.D) :=
  Coord.blockDiagonal_small fun j => (h.comp (M.flat_small j.2 hn)).mono
    (by linarith [M.log_S, M.h.fee_tiny])

theorem transform_small {s : M.Save} {m n : ℕ} (hm : m ≤ B.ib) (hn : n ≤ B.ib)
    {A : Matrix M.State M.State qbar} {a : ℝ} (h : MatSmall a (A.map s.emb)) :
    MatSmall (a + 8 * tiny B M.D) (M.transform s.emb s.basis m n A) :=
  (h.change (M.gauge_small s.small hn) (M.gauge_small s.small hm)).mono
    (by linarith [M.log_state, M.h.fee_tiny])

/-! ### Column instructions -/

def depth (i : B.Island) : ℕ := i.elim 0 (fun j => j.val + 1)
def route (i : B.Island) : Mode := i.elim .front (fun _ => .back)

theorem depth_le (i : B.Island) : depth i ≤ B.ib := by
  cases i with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt

theorem ports_route {i : B.Island} {pad : B.Pad} {a : ℝ}
    {clean : X → Matrix M.Mark M.Mark ℂ}
    (h : Ported Prod.fst (B.reads pad i) a (fun x => M.relabel (clean x))) :
    M.Ports pad (route i) a clean := by
  cases i with
  | none => exact h
  | some j =>
    exact h.relax (slot' := fun _ => ()) (read' := fun _ => allBack pad)
      (fun _ _ _ => rfl) (fun _ _ _ he => congrFun (congrFun he j) _)

section Column

variable (i : B.Island) (c : B.Col)

def readCol (y : B.Arg i) : Matrix M.State M.State qbar :=
  Matrix.blockDiagonal (fun j : M.J => M.C.raw i j.2 c y)

theorem readCol_height : MatHeight (M.macroCost (delta B)) (M.readCol i c) := by
  have h k : MatHeight (tiny B M.D) (M.C.raw i k c) :=
    matHeight_iff.mpr (M.valid.height ..)
  refine (MatHeight.collect h ?_).mono ?_
  swap
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, macroCost]
    linarith only [M.h.room, M.h.fee_tiny, M.h.tiny_pos,
      mul_le_mul_of_nonneg_right M.h.L_b M.h.tiny_pos.le]
  · intro y u v
    rw [readCol, Matrix.blockDiagonal_apply]
    split
    · exact fun _ => ⟨_, _, _, _, rfl⟩
    · simp

theorem readCol_map (y : B.Arg i) (e : qbar →+* ℂ) :
    (M.readCol i c y).map e =
      Matrix.blockDiagonal (fun j : M.J => (M.C.raw i j.2 c y).map e) := by
  ext
  simp only [readCol, Matrix.map_apply, Matrix.blockDiagonal_apply]
  split <;> simp

theorem col_rank :
    ∑ _ : M.J, M.C.rankBudget ≤ delta B * M.rank := by
  rw [rank, Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Columns.rankBudget, ← mul_div_assoc (delta B), le_div_iff₀ rate_pos]
  have e := mul_le_mul_of_nonneg_right M.h.rank_col
    (show (0:ℝ) ≤ Fintype.card M.C.S * Fintype.card M.J by positivity)
  convert e using 1
  ring

theorem readCol_near {y : B.Arg i} {e : qbar →+* ℂ} {G : M.C.Basis} {a : ℝ}
    {clean : B.Slot → Matrix M.C.Labels M.C.Labels ℂ}
    (h : ∀ k, Near M.C.rankBudget a
      (M.C.express M.β G i k ((M.C.raw i k c y).map e))
      (clean k)) :
    Near (delta B * M.rank) a
      (M.transform e G (depth i) (depth i) (M.readCol i c y))
      (Matrix.blockDiagonal fun j : M.J => clean j.2) := by
  rw [transform, readCol_map, gauge, Coord.blockDiagonal_change]
  exact (Near.blockDiagonal (fun j : M.J => h j.2)).mono M.col_rank le_rfl

theorem runCol (arg : X → B.Arg i) :
    M.Runs (route i) (depth i) (depth i)
      (fun x r => colPhase M.κ i c (arg x) (r i)) (delta B) := by
  refine ⟨fun x => MatSmall.diagonal (fun m => ?_), _,
    (M.readCol_height i c).precomp arg, fun x => ?_, fun s => ?_⟩
  · simpa [colPhase, AddChar.norm_apply] using Real.one_le_exp M.ref_delta
  · have H := M.readCol_near i c (e := refEmb) (fun k => M.col_ref i k c (arg x))
    unfold Columns.ideal at H
    rw [Matrix.blockDiagonal_diagonal] at H
    exact H.mono le_rfl (by linarith only [M.ref_delta])
  · choose clean hPort hNear using fun k => s.col i k c
    refine ⟨fun x => ?_,
      fun x => Matrix.blockDiagonal fun j => clean j.2 (arg x),
      M.ports_route ?_, fun x => ?_⟩
    · have ht : MatSmall (tiny B M.D) ((M.readCol i c (arg x)).map s.emb) := by
        rw [readCol_map]
        exact MatSmall.blockDiagonal (fun _ => s.raw_small _ _ _ _)
      exact (M.transform_small (depth_le i) (depth_le i) ht).mono
        (by linarith [M.macro_delta, M.h.tiny_pos])
    · refine (Ported.mux (fun k => (hPort k).precomp arg) ?_).mono M.h.port_col
      intro x a' k' m' j' z' a k m j z
      change Matrix.blockDiagonal (fun j : M.J => clean j.2 (arg x))
        ((a',m',z'),j',k') ((a,m,z),j,k) = _
      by_cases hk : k' = k <;>
        simp [Matrix.blockDiagonal_apply, hk]
    · refine (M.readCol_near i c (fun k => hNear k (arg x))).mono le_rfl ?_
      have h : rate B ≤ (B.b : ℝ)^1000 := M.h.rate_b.trans (le_self_pow₀ bb_one (by decide))
      linarith only [mul_le_mul_of_nonneg_right h M.h.Dpos.le, M.macro_delta_nonneg]

end Column
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
