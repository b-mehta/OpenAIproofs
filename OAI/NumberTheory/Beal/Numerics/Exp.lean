module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

section
-- merged from OAI.NumberTheory.Beal.Numerics.Raw

/-!
Raw fractions for the `beal_num` tactic.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

/-- Raw fraction. We interpret denominator zero as denominator one,
so proofs of correctness don't need nonzero side conditions. -/
structure Q where
  n : Int
  d : Nat
  deriving Inhabited, Repr, BEq

namespace Q

def den (a : Q) : Nat := a.d.max 1

noncomputable def val (a : Q) : ℝ := a.n / (a.den : ℝ)

theorem den_pos (a : Q) : 0 < a.den :=
  Nat.succ_le_iff.mp (le_max_right ..)

theorem pos (a : Q) : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos

theorem val_mk (n : Int) (d : Nat) (h : 0 < d) :
    val ⟨n, d⟩ = n / (d : ℝ) := by
  simp [val, den, Nat.max_eq_left (show 1 ≤ d from h)]

def int (n : Int) : Q := ⟨n, 1⟩
def nat (n : Nat) : Q := int n
def zero : Q := nat 0
def one : Q := nat 1

@[simp] theorem val_int (n : Int) : (int n).val = n := by simp [int, val, den]
@[simp] theorem val_nat (n : Nat) : (nat n).val = n := by simp [nat]
@[simp] theorem val_zero : zero.val = 0 := by simp [zero]
@[simp] theorem val_one : one.val = 1 := by simp [one]

variable (a b : Q)

def ble : Bool := a.n * b.den ≤ b.n * a.den

@[simp] theorem ble_spec : a.ble b = true ↔ a.val ≤ b.val := by
  rw [val, val, div_le_div_iff₀ a.pos b.pos, ble, decide_eq_true_eq]
  norm_cast

def min : Q := if a.ble b then a else b
def max : Q := if a.ble b then b else a

@[simp] theorem val_min : (a.min b).val = Min.min a.val b.val := by
  simp only [min, ble_spec]; split <;> simp <;> linarith

@[simp] theorem val_max : (a.max b).val = Max.max a.val b.val := by
  simp only [max, ble_spec]; split <;> simp <;> linarith

def neg : Q := ⟨-a.n, a.den⟩
def add : Q := ⟨a.n*b.den + b.n*a.den, a.den*b.den⟩
def mul : Q := ⟨a.n*b.n, a.den*b.den⟩

@[simp] theorem val_neg : a.neg.val = -a.val := by
  rw [neg, val_mk _ _ a.den_pos, val, Int.cast_neg, neg_div]

@[simp] theorem val_add : (a.add b).val = a.val + b.val := by
  rw [add, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_add_div _ _ a.pos.ne' b.pos.ne']
  push_cast
  ring

@[simp] theorem val_mul : (a.mul b).val = a.val * b.val := by
  rw [mul, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_mul_div_comm]
  push_cast
  rfl

def inv : Q :=
  if a.n = 0 then zero
  else ⟨if 0 ≤ a.n then a.den else -(a.den : Int), a.n.natAbs⟩

@[simp] theorem val_inv : a.inv.val = a.val⁻¹ := by
  rw [show a.val = a.n / (a.den : ℝ) from rfl, inv, inv_div]
  split
  next h => simp [h]
  next h =>
    rw [val_mk _ _ (Int.natAbs_pos.mpr h), show (a.n.natAbs : ℝ) = |(a.n : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    split
    next hn =>
      push_cast
      rw [abs_of_nonneg (by exact_mod_cast hn)]
    next hn =>
      push_cast
      rw [abs_of_nonpos (by exact_mod_cast (not_le.mp hn).le), neg_div_neg_eq]

/-- Power keeping natural exponentiation on unsigned data. -/
def pow (k : Nat) : Q :=
  let c : Int := (a.n.natAbs ^ k : Nat)
  ⟨if a.n < 0 && k % 2 == 1 then -c else c, a.den ^ k⟩

@[simp] theorem val_pow (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp only [pow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [val_mk _ _ (pow_pos a.den_pos k), val, div_pow, Nat.cast_pow (α:=ℝ)]
  congr 1
  by_cases h : a.n < 0
  · have hn : (a.n : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [h, true_and, ← Nat.odd_iff]
    split
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, hk.neg_pow, neg_neg]
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, (Nat.not_odd_iff_even.mp hk).neg_pow]
  · have hn : 0 ≤ (a.n : ℝ) := by exact_mod_cast not_lt.mp h
    rw [ite_eq_right (fun hh => h hh.1)]
    push_cast
    rw [abs_of_nonneg hn]

end Q
end OAI.NumberTheory.Beal.Numerics
end

end

section
-- merged from OAI.NumberTheory.Beal.Numerics.Interval

/-!
Interval rules for `beal_num`.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

structure I where
  l : Q
  u : Q
  deriving Inhabited, Repr

/-- Certified interval. -/
def P (x : ℝ) (a : I) : Prop := a.l.val ≤ x ∧ x ≤ a.u.val

def Q.lt (a b : Q) : Bool := ! b.ble a

@[simp] theorem Q.lt_spec (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  simp only [lt, Bool.not_eq_true', ← Bool.not_eq_true, Q.ble_spec, not_le]

namespace I

variable (a b : I)

def exact (q : Q) : I := ⟨q,q⟩

def neg : I := ⟨a.u.neg, a.l.neg⟩
def min : I := ⟨a.l.min b.l, a.u.min b.u⟩
def max : I := ⟨a.l.max b.l, a.u.max b.u⟩
def abs : I := (exact Q.zero).max (a.max a.neg)
def add : I := ⟨a.l.add b.l, a.u.add b.u⟩
def sub : I := a.add b.neg

def scale (q : Q) : I :=
  if Q.zero.ble q then ⟨a.l.mul q, a.u.mul q⟩
  else ⟨a.u.mul q, a.l.mul q⟩

def hull : I := ⟨a.l.min b.l, a.u.max b.u⟩
def mul : I := (a.scale b.l).hull (a.scale b.u)

/-- Inversion allowed when interval avoids zero. -/
def away : Bool := Q.zero.lt a.l || a.u.lt Q.zero
def inv : I := ⟨a.u.inv, a.l.inv⟩
def div : I := a.mul b.inv

def pow (n : Nat) : I :=
  let c := if n%2 == 1 then a else a.abs
  ⟨c.l.pow n, c.u.pow n⟩

end I

variable {x y : ℝ} {a b : I}

theorem P.neg (hx : P x a) : P (-x) a.neg := by
  simpa [P,I.neg] using And.intro hx.2 hx.1

theorem P.add (hx : P x a) (hy : P y b) : P (x+y) (a.add b) := by
  simp only [P,I.add,Q.val_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem P.sub (hx : P x a) (hy : P y b) : P (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem P.min (hx : P x a) (hy : P y b) : P (min x y) (a.min b) := by
  simp only [P,I.min,Q.val_min]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem P.max (hx : P x a) (hy : P y b) : P (max x y) (a.max b) := by
  simp only [P,I.max,Q.val_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem P.zero : P 0 (I.exact Q.zero) := by simp [P,I.exact]

theorem P.abs (hx : P x a) : P |x| a.abs := by
  rw [← max_eq_right (abs_nonneg x), abs_eq_max_neg]
  exact P.zero.max (hx.max hx.neg)

theorem P.pow (hx : P x a) (n : Nat) : P (x^n) (a.pow n) := by
  simp only [I.pow, beq_iff_eq, ← Nat.odd_iff, P, Q.val_pow]
  split
  next h => exact ⟨h.pow_le_pow.mpr hx.1, h.pow_le_pow.mpr hx.2⟩
  next h =>
    rw [← (Nat.not_odd_iff_even.mp h).pow_abs x]
    have hl : 0 ≤ a.abs.l.val := by simp [I.abs,I.max,I.exact]
    exact ⟨pow_le_pow_left₀ hl hx.abs.1 _, pow_le_pow_left₀ (abs_nonneg x) hx.abs.2 _⟩

private theorem P.scale (hx : P x a) (q : Q) : P (x*q.val) (a.scale q) := by
  simp only [I.scale,Q.ble_spec,Q.val_zero]
  split
  next h =>
    simp only [P,Q.val_mul]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 h, mul_le_mul_of_nonneg_right hx.2 h⟩
  next h =>
    simp only [P,Q.val_mul]
    have h' := (not_le.mp h).le
    exact ⟨mul_le_mul_of_nonpos_right hx.2 h', mul_le_mul_of_nonpos_right hx.1 h'⟩

theorem P.mul (hx : P x a) (hy : P y b) : P (x*y) (a.mul b) := by
  simp only [P,I.mul,I.hull,Q.val_min,Q.val_max]
  have hl := hx.scale b.l
  have hu := hx.scale b.u
  rcases le_total 0 x with h|h
  · exact ⟨(min_le_left ..).trans (hl.1.trans (mul_le_mul_of_nonneg_left hy.1 h)),
      (mul_le_mul_of_nonneg_left hy.2 h).trans (hu.2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans (hu.1.trans (mul_le_mul_of_nonpos_left hy.2 h)),
      (mul_le_mul_of_nonpos_left hy.1 h).trans (hl.2.trans (le_max_left ..))⟩

theorem P.inv (hx : P x a) (h : a.away = true) : P x⁻¹ a.inv := by
  simp only [P,I.inv,Q.val_inv]
  simp only [I.away,Bool.or_eq_true,Q.lt_spec,Q.val_zero] at h
  rcases h with h|h
  · exact ⟨inv_anti₀ (h.trans_le hx.1) hx.2, inv_anti₀ h hx.1⟩
  · have hx' := hx.2.trans_lt h
    exact ⟨(inv_le_inv_of_neg h hx').mpr hx.2,
      (inv_le_inv_of_neg hx' (hx.1.trans_lt hx')).mpr hx.1⟩

theorem P.div (hx : P x a) (hy : P y b) (h : b.away = true) : P (x/y) (a.div b) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)

theorem P.one : P 1 (I.exact Q.one) := by simp [P,I.exact]

theorem P.natCast (n : Nat) : P n (I.exact (Q.nat n)) := by simp [P,I.exact]

theorem P.intCast (n : Int) : P n (I.exact (Q.int n)) := by simp [P,I.exact]

def Q.sci (n : Nat) (s : Bool) (e : Nat) : Q :=
  if s then ⟨n, 10^e⟩ else Q.nat (n*10^e)

theorem P.sci (n : Nat) (s : Bool) (e : Nat) :
    P (OfScientific.ofScientific n s e) (I.exact (Q.sci n s e)) := by
  rw [NNRatCast.ofScientific_eq_ite]
  simp only [P,I.exact,Q.sci]
  split
  · rw [Q.val_mk _ _ (by positivity), NNRat.cast_divNat]
    simp
  · simp

theorem P.le (hx : P x a) (hy : P y b) (h : a.u.ble b.l = true) : x ≤ y :=
  hx.2.trans (((Q.ble_spec ..).mp h).trans hy.1)

theorem P.lt (hx : P x a) (hy : P y b) (h : a.u.lt b.l = true) : x < y :=
  hx.2.trans_lt (((Q.lt_spec ..).mp h).trans_le hy.1)

end OAI.NumberTheory.Beal.Numerics
end

end

/-!
Elementary transcendental bounds for `beal_num`.

Compute exp from below by flooring a tangent, then repeatedly
squaring and flooring; this is simple and runs on natural number
primitives. For log we verify guesses using exp.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

open Real

namespace Q

/-- Fixed-point squaring. -/
def step (d n : Nat) : Nat := Nat.div (Nat.mul n n) d

/-- Iterates fixed-point squaring. -/
def sqs (d n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => step d (sqs d n k)

theorem step_le {d n : Nat} (hd : 0 < d) :
    (step d n : ℝ) / d ≤ ((n : ℝ) / d)^2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have : (step d n : ℝ) * d ≤ (n : ℝ) * n := by
    exact_mod_cast Nat.div_mul_le_self (n*n) d
  field_simp
  simpa only [sq] using this

theorem sqs_le {d n : Nat} {x : ℝ} (hd : 0 < d)
    (h : (n : ℝ) / d ≤ exp x) (k : Nat) :
    (sqs d n k : ℝ) / d ≤ exp (x * 2^k) := by
  induction k with
  | zero => simpa [sqs]
  | succ k ih =>
    rw [sqs, pow_succ, ← mul_assoc, mul_two, exp_add, ← sq]
    exact (step_le hd).trans (pow_le_pow_left₀ (by positivity) ih _)

def floorScaled (a : Q) (d : Nat) : Nat := a.n.toNat * d / a.den

theorem floorScaled_le (a : Q) {d : Nat} (hd : 0 < d) :
    (a.floorScaled d : ℝ) / d ≤ Max.max a.val 0 := by
  by_cases hn : 0 ≤ a.n
  · apply le_max_of_le_left
    rw [val, div_le_div_iff₀ (by positivity) a.pos]
    have h : (a.floorScaled d : ℝ) * a.den ≤ (a.n.toNat : ℝ) * d := by
      exact_mod_cast Nat.div_mul_le_self (a.n.toNat * d) a.den
    rwa [← Int.cast_natCast (R:=ℝ) a.n.toNat, Int.toNat_of_nonneg hn] at h
  · simp [floorScaled, Int.toNat_of_nonpos (not_le.mp hn).le]

def tangent (a : Q) (k : Nat) : Q :=
  (a.mul (nat (2^k)).inv).add one

def expLower (a : Q) (k prec : Nat) : Q :=
  let d := prec+1
  ⟨sqs d ((a.tangent k).floorScaled d) k, d⟩

theorem expLower_le (a : Q) (k prec : Nat) :
    (a.expLower k prec).val ≤ exp a.val := by
  have hd := Nat.succ_pos prec
  rw [expLower, val_mk _ _ hd, Int.cast_natCast]
  have hl : ((a.tangent k).floorScaled (prec+1) : ℝ) / (prec+1 : Nat) ≤
      exp (a.val / 2^k) := by
    refine (floorScaled_le _ hd).trans (max_le ?_ (exp_pos _).le)
    simpa [tangent,div_eq_mul_inv] using add_one_le_exp (a.val / 2^k)
  simpa only [div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] using sqs_le hd hl k

end Q

variable {a : I} {x : ℝ}

def I.exp (a : I) (k p : Nat) : I :=
  ⟨a.l.expLower k p, (a.u.neg.expLower k p).inv⟩

def I.expOK (a : I) (k p : Nat) : Bool :=
  Q.zero.lt (a.u.neg.expLower k p)

theorem P.exp (hx : P x a) (k p : Nat) (h : a.expOK k p = true) :
    P (Real.exp x) (a.exp k p) := by
  simp only [P,I.exp,Q.val_inv]
  refine ⟨(Q.expLower_le ..).trans (exp_le_exp.mpr hx.1), ?_⟩
  simp only [I.expOK,Q.lt_spec,Q.val_zero] at h
  have hh := inv_anti₀ h (Q.expLower_le ..)
  rw [Q.val_neg, exp_neg, inv_inv] at hh
  exact (exp_le_exp.mpr hx.2).trans hh

def I.logOK (a : I) (k p : Nat) (b : I) : Bool :=
  Q.zero.lt a.l &&
  Q.one.ble ((b.l.neg.expLower k p).mul a.l) &&
  a.u.ble (b.u.expLower k p)

theorem P.log (hx : P x a) (k p : Nat) (b : I) (h : a.logOK k p b = true) :
    P (Real.log x) b := by
  simp only [I.logOK,Bool.and_eq_true,Q.lt_spec,Q.ble_spec,Q.val_zero,Q.val_one,Q.val_mul] at h
  rcases h with ⟨⟨ha,h₁⟩,h₂⟩
  have hp := ha.trans_le hx.1
  rw [P, le_log_iff_exp_le hp, log_le_iff_le_exp hp]
  refine ⟨?_, hx.2.trans (h₂.trans (Q.expLower_le ..))⟩
  have hh := h₁.trans (mul_le_mul (Q.expLower_le ..) hx.1 ha.le (exp_pos _).le)
  rw [Q.val_neg, exp_neg, ← div_eq_inv_mul, one_le_div (exp_pos _)] at hh
  exact hh

def I.sqrtOK (a b : I) : Bool :=
  (b.l.pow 2).ble (Q.zero.max a.l) &&
  Q.zero.ble b.u && a.u.ble (b.u.pow 2)

theorem P.sqrt (hx : P x a) (b : I) (h : a.sqrtOK b = true) :
    P (Real.sqrt x) b := by
  simp only [I.sqrtOK,Bool.and_eq_true,Q.ble_spec,Q.val_pow,Q.val_max,Q.val_zero] at h
  rcases h with ⟨⟨hl,h₀⟩,hu⟩
  refine ⟨?_, (Real.sqrt_le_iff).mpr ⟨h₀,hx.2.trans hu⟩⟩
  rcases le_max_iff.mp hl with h|h
  · exact le_trans (by nlinarith only [h] : b.l.val ≤ 0) (sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (h.trans hx.1)

theorem P.rpow (hx : P x a) (y : ℝ) (b : I)
    (h : Q.zero.lt a.l = true) (hh : P (Real.exp (Real.log x * y)) b) :
    P (x ^ y) b := by
  simp only [Q.lt_spec,Q.val_zero] at h
  rwa [Real.rpow_def_of_pos (h.trans_le hx.1)]

end OAI.NumberTheory.Beal.Numerics
