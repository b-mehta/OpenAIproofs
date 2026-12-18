module

public import OAI.NumberTheory.Beal.Rate

section
-- merged from OAI.NumberTheory.Beal.Rate.Ladder

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

/-- Half-width of the central range. -/
@[expose] public def cap : ℤ := 100000000000000000000
/-- Number of steps per unit exponent. -/
@[expose] public def res : ℤ := 1000000

theorem cap_pos : 0 < cap := by decide

section

noncomputable section

variable (s : Rate)

def step : ℝ := log (s.r 1) / res

theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'

theorem one_le_step : 1 ≤ step s := (by norm_num : (1 : ℝ) ≤ 10^24).trans (step_big s)

theorem seam : 2 * ((cap:ℝ) * step s) ≤ exp (step s) := by
  have h0 : 0 ≤ step s := zero_le_one.trans (one_le_step s)
  have hB : 4 * (cap:ℝ) ≤ step s :=
    (show 4 * (cap:ℝ) ≤ 10^24 by norm_num [cap]).trans (step_big s)
  linarith [mul_le_mul_of_nonneg_right hB h0,
    Real.quadratic_le_exp_of_nonneg h0]

/-- Log coordinates on the ladder. -/
def f (i : ℤ) : ℝ :=
  if _ : cap < i then exp (f (i-cap))
  else if _ : i < -cap then - exp (f (-i-cap))
  else i * step s
termination_by i.natAbs
decreasing_by
  all_goals have := cap_pos; omega

theorem f_core {i} (hl : -cap ≤ i) (hh : i ≤ cap) :
    f s i = i * step s := by
  rw [f, dite_eq_right hh.not_gt, dite_eq_right hl.not_gt]

theorem f_tail {i} (hi : cap < i) :
    f s i = exp (f s (i-cap)) := by rw [f, dite_eq_left hi]

theorem f_low {i} (hi : i < -cap) :
    f s i = -exp (f s (-i-cap)) := by
  have hh : ¬ cap < i := by have := cap_pos; omega
  rw [f, dite_eq_right hh, dite_eq_left hi]

@[simp] theorem f_zero : f s 0 = 0 := by
  rw [f_core s (by decide) (by decide), Int.cast_zero, zero_mul]

theorem f_one : f s 1 = step s := by
  rw [f_core s (by decide) (by decide), Int.cast_one, one_mul]

@[simp] theorem f_neg (i) : f s (-i) = -f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h, f_low s (neg_lt_neg h), neg_neg]
  rcases lt_or_ge i (-cap) with h'|h'
  · rw [f_low s h', f_tail s (by omega : cap < -i), neg_neg]
  rw [f_core s h' h, f_core s (neg_le_neg h) (by omega), Int.cast_neg, neg_mul]

theorem f_add_cap {i} (hi : 0 < i) :
    f s (i+cap) = exp (f s i) := by
  rw [f_tail s (by omega : cap < i+cap), add_sub_cancel_right]

theorem f_nonneg {i} (hi : 0 ≤ i) : 0 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    positivity
  rw [f_core s ((by decide : -cap ≤ 0).trans hi) h]
  exact mul_nonneg (by exact_mod_cast hi) (zero_le_one.trans (one_le_step s))

theorem one_le_f {i} (hi : 0 < i) : 1 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    exact one_le_exp (f_nonneg s (sub_nonneg.mpr h.le))
  rw [f_core s ((by decide : -cap ≤ 0).trans hi.le) h]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  exact one_le_mul_of_one_le_of_one_le hi' (one_le_step s)

theorem gap_aux (i : ℤ) (hi : 0 ≤ i) :
    1 + f s i ≤ f s (i+1) ∧ (cap ≤ i → 2 * f s i ≤ f s (i+1)) := by
  have hc := cap_pos
  rcases lt_or_ge i cap with h|h
  · refine ⟨?_, fun hn => (h.not_ge hn).elim⟩
    rw [f_core s (i := i) (by omega) h.le,
      f_core s (i := i+1) (by omega) (by omega), Int.cast_add, Int.cast_one,
      add_mul, one_mul]
    rw [add_comm]
    gcongr
    exact one_le_step s
  suffices hh : 2 * f s i ≤ f s (i+1) from
    ⟨(by rw [two_mul] at hh
         exact (add_le_add (one_le_f s (hc.trans_le h)) le_rfl).trans hh), fun _ => hh⟩
  rcases h.eq_or_lt with rfl|h
  · rw [add_comm, f_add_cap s zero_lt_one, f_one, f_core s (by decide) le_rfl]
    exact seam s
  have ih := (gap_aux (i-cap) (by omega)).1
  rw [f_tail s h, f_tail s (by omega : cap < i+1), show i+1-cap=i-cap+1 by omega]
  calc
    _ ≤ exp 1 * _ := mul_le_mul_of_nonneg_right
      (by simpa only [one_add_one_eq_two] using add_one_le_exp 1) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr ih
termination_by i.toNat
decreasing_by have := cap_pos; omega

theorem gap (i) : 1 + f s i ≤ f s (i+1) := by
  rcases lt_or_ge i 0 with h|h
  · have t := (gap_aux s (-(i+1)) (by omega)).1
    rw [f_neg, show -(i+1)+1 = -i by omega, f_neg] at t
    linarith
  exact (gap_aux s i h).1

theorem f_strictMono : StrictMono (f s) := by
  apply strictMono_int_of_lt_succ
  intro i
  exact (lt_add_of_pos_left _ zero_lt_one).trans_le (gap s i)

end

end

@[expose] public section

/-- Upper product rounding in the core-core case. -/
def plusCore (i j : ℤ) : ℤ :=
  if cap < i+j then cap+1
  else if i+j < -cap then -cap
  else i+j

/-- Upper product rounding when the first index is furthest out. -/
def plusTail (i j : ℤ) : ℤ :=
  if i == -j then 0
  else if 0 < j then i+1 else i

/-- Product, rounded up. -/
def plus (i j : ℤ) : ℤ :=
  if i.natAbs ≤ cap.toNat && j.natAbs ≤ cap.toNat then plusCore i j
  else if i.natAbs < j.natAbs then plusTail j i
  else plusTail i j

/-- Square root, rounded up. -/
def half (i : ℤ) : ℤ :=
  if cap < i then i
  else if i < -cap then i+1
  else (i+1) / 2

end

noncomputable section

variable (s : Rate)

theorem plusCore_bound {i j : ℤ} (hi : i.natAbs ≤ cap.toNat) (hj : j.natAbs ≤ cap.toNat) :
    f s i + f s j ≤ f s (plusCore i j) := by
  have hc := cap_pos
  unfold plusCore
  split
  · refine (add_le_add ((f_strictMono s).monotone (show i ≤ cap by omega))
      ((f_strictMono s).monotone (show j ≤ cap by omega))).trans ?_
    rw [← two_mul]
    exact (gap_aux s cap hc.le).2 le_rfl
  · rw [f_core s (i := i) (by omega) (by omega),
        f_core s (i := j) (by omega) (by omega), ← add_mul, ← Int.cast_add]
    split
    · next h =>
        rw [f_core s le_rfl (by omega : -cap ≤ cap)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le)
          (zero_le_one.trans (one_le_step s))
    · rw [f_core s (i := i+j) (by omega) (by omega)]

theorem plusTail_bound {i j : ℤ} (hi : cap.toNat < i.natAbs) (hj : j.natAbs ≤ i.natAbs) :
    f s i + f s j ≤ f s (plusTail i j) := by
  unfold plusTail
  simp only [beq_iff_eq]
  split
  · next h => rw [h, f_neg, neg_add_cancel, f_zero]
  have hc := cap_pos
  split
  · rcases lt_or_ge i 0 with h|h
    · have h1 : f s j ≤ f s (-(i+1)) :=
        (f_strictMono s).monotone (by omega)
      have h2 := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
      rw [show -(i+1)+1 = -i by omega, f_neg, f_neg] at h2
      rw [f_neg] at h1
      linarith only [h1, h2]
    · have h1 : f s j ≤ f s i := (f_strictMono s).monotone (by omega)
      refine (add_le_add le_rfl h1).trans ?_
      rw [← two_mul]
      exact (gap_aux s i h).2 (by omega)
  · have : f s j ≤ f s 0 := (f_strictMono s).monotone (by omega)
    exact add_le_of_nonpos_right (by simpa using this)

theorem plus_bound (i j : ℤ) :
    f s i + f s j ≤ f s (plus i j) := by
  unfold plus
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h => exact plusCore_bound s h.1 h.2
  split
  · rw [add_comm]
    exact plusTail_bound s (by omega) (by omega)
  exact plusTail_bound s (by omega) (by omega)

theorem half_bound (i : ℤ) :
    f s i ≤ 2 * f s (half i) := by
  have hc := cap_pos
  unfold half
  split
  · rw [two_mul]
    exact le_add_of_nonneg_right (f_nonneg s (by omega))
  split
  · have h := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
    rw [show -(i+1)+1 = -i by omega, f_neg, f_neg, mul_neg] at h
    exact neg_le_neg_iff.mp h
  rw [f_core s (i := i) (by omega) (by omega),
      f_core s (i := (i+1)/2) (by omega) (by omega), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_step s))
  exact_mod_cast (show i ≤ 2 * ((i+1)/2) by omega)

end

public section
noncomputable section

variable (s : Rate)

/-- Ladder indexed by integer. Definition hidden; use the rounding lemmas. -/
def L (i : ℤ) := exp (f s i)

theorem L_pos (i) : 0 < L s i := exp_pos _

theorem L_strictMono : StrictMono (L s) := exp_strictMono.comp (f_strictMono s)

theorem L_zero : L s 0 = 1 := by rw [L, f_zero, exp_zero]

theorem L_neg (i) : L s (-i) = (L s i)⁻¹ := by rw [L, f_neg, exp_neg]; rfl

theorem L_gap {i j} (h : i < j) : 2 * L s i ≤ L s j := by
  have e : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp 1
  refine (mul_le_mul_of_nonneg_right e (L_pos ..).le).trans ?_
  rw [L, L, ← exp_add]
  exact exp_le_exp.mpr ((gap s i).trans ((f_strictMono s).monotone (by omega)))

theorem L_mul (i j) : L s i * L s j ≤ L s (plus i j) := by
  unfold L
  rw [← exp_add]
  exact exp_le_exp.mpr (plus_bound ..)

theorem L_mul_lower (i j) : L s (-(plus (-i) (-j))) ≤ L s i * L s j := by
  have h := plus_bound s (-i) (-j)
  rw [f_neg, f_neg, ← neg_add] at h
  unfold L
  rw [← exp_add, f_neg]
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)

theorem L_sqrt (i) : √(L s i) ≤ L s (half i) := by
  refine (sqrt_le_iff).mpr ⟨(L_pos ..).le, ?_⟩
  unfold L
  rw [sq, ← exp_add, ← two_mul]
  exact exp_le_exp.mpr (half_bound ..)

theorem L_sqrt_lower (i) : L s (-half (-i)) ≤ √(L s i) := by
  refine le_sqrt_of_sq_le ?_
  have h := half_bound s (-i)
  unfold L
  rw [sq, ← exp_add, ← two_mul, f_neg, mul_neg]
  rw [f_neg] at h
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)

theorem L_one_big : 10^30 ≤ L s 1 := by
  rw [L, f_one]
  refine le_trans ?_ (seam s)
  have hc : 0 ≤ (cap : ℝ) := by exact_mod_cast cap_pos.le
  calc
    _ ≤ 2 * ((cap : ℝ) * 10^24) := by norm_num [cap]
    _ ≤ _ := by gcongr; exact step_big s

theorem L_rate (k : ℤ) (hk : (k*res).natAbs ≤ cap.toNat) :
    s.r k = L s (k*res) := by
  have := cap_pos
  apply log_injOn_pos (s.r_pos k) (L_pos ..)
  rw [L, log_exp, f_core s (i := k*res) (by omega) (by omega), s.log_r, step,
    Int.cast_mul, mul_assoc]
  rw [mul_div_cancel₀ _ (by norm_num [res] : (res:ℝ) ≠ 0)]

theorem L_exp {i} (hi : 0 < i) : exp (L s i) = L s (i+cap) := by
  unfold L
  rw [f_add_cap s hi]

theorem L_log {i} (hi : cap < i) : log (L s i) = L s (i-cap) := by
  unfold L
  rw [log_exp, f_tail s hi]

theorem L_log_neg (i) : log (L s (-i)) = - log (L s i) := by rw [L_neg, log_inv]

theorem L_log_big {i} (hi : 0 < i) : 1 ≤ log (L s i) := by
  rw [L, log_exp]
  exact one_le_f s hi

theorem L_log_core {i} (hi : i ≤ cap) : log (L s i) ≤ L s 1 := by
  rw [L, log_exp, L, f_one]
  refine ((f_strictMono s).monotone hi).trans ?_
  rw [f_core s (by decide) le_rfl]
  refine le_trans ?_ (seam s)
  rw [two_mul]
  have hs := one_le_step s
  have hc := cap_pos
  exact le_add_of_nonneg_right (by positivity)

end
end

end OAI.NumberTheory.Beal.Rate.Ladder

end

/-! Internal ladder rounding lemmas for the rates tactic: signed upper bounds. -/

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

@[expose] public section

/-- A signed ladder rung, zero or positive infinity. -/
inductive U where
  | pos (i : ℤ)
  | zero
  | neg (i : ℤ)
  | any
  deriving BEq, Repr, Inhabited

namespace U

/-- Upper bound denoted. -/
def B (s : Rate) (x : ℝ) : U → Prop
  | pos i => x ≤ L s i
  | zero => x ≤ 0
  | neg i => x ≤ -L s i
  | any => True

variable {s : Rate} {x y : ℝ}

theorem B.mono {u : U} (hy : u.B s y) (h : x ≤ y) : u.B s x := by
  cases u
  · exact h.trans hy
  · exact h.trans hy
  · exact h.trans hy
  · trivial

def le : U → U → Bool
  | any, any => true
  | any, _ => false
  | pos i, pos j => decide (i ≤ j)
  | pos _, any => true
  | pos _, _ => false
  | zero, neg _ => false
  | zero, _ => true
  | neg i, neg j => decide (j ≤ i)
  | neg _, _ => true

def max (u v : U) := if u.le v then v else u
def min (u v : U) := if u.le v then u else v

theorem B.weaken {u v : U} (h : u.B s x) (hl : u.le v = true) : v.B s x := by
  cases u <;> cases v <;> simp [le, B] at *
  · exact h.trans ((L_strictMono s).monotone hl)
  · exact h.trans (L_pos ..).le
  · exact h
  · exact h.trans ((neg_nonpos.mpr (L_pos ..).le).trans (L_pos ..).le)
  · exact h.trans (neg_nonpos.mpr (L_pos ..).le)
  · exact h.trans (neg_le_neg ((L_strictMono s).monotone hl))

variable {u v : U}

theorem B.min_same (hu : u.B s x) (hv : v.B s x) : (u.min v).B s x := by
  unfold min; split <;> assumption

theorem B.max_left (hu : u.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hu.weaken ‹_›
  · exact hu

theorem B.max_right (hv : v.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hv
  next h =>
    apply hv.weaken
    cases u <;> cases v <;> simp [le] at h ⊢ <;> exact h.le

def addMixed (i j : ℤ) : U :=
  if i < j then neg (j - 1) else if j < i then pos i else zero

theorem addMixed_B (s : Rate) (i j : ℤ) : B s (L s i + -L s j) (addMixed i j) := by
  unfold addMixed
  split
  · next h =>
      have h₁ := (L_strictMono s).monotone (show i ≤ j-1 by omega)
      have h₂ := L_gap s (show j-1 < j by omega)
      simp only [B]
      linarith
  split
  · exact add_le_of_nonpos_right (neg_nonpos.mpr (L_pos ..).le)
  · rw [show i = j by omega, add_neg_cancel]
    exact le_refl _

def add : U → U → U
  | any, _ => any
  | zero, y => y
  | pos _, any => any
  | pos i, zero => pos i
  | pos i, pos j => pos (Max.max i j + 1)
  | pos i, neg j => addMixed i j
  | neg _, any => any
  | neg i, zero => neg i
  | neg i, pos j => addMixed j i
  | neg i, neg j => neg (Max.max i j)

theorem B.add (hx : u.B s x) (hy : v.B s y) : (u.add v).B s (x+y) := by
  cases u
  case any => simp [U.add, B]
  case zero =>
    simpa only [U.add] using (hy.mono (show x+y ≤ y from add_le_of_nonpos_left hx))
  case pos i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      simp only [U.add, B] at *
      have h := L_gap s (show Max.max i j < Max.max i j + 1 by omega)
      rw [two_mul] at h
      exact (add_le_add (hx.trans ((L_strictMono s).monotone (le_max_left ..)))
        (hy.trans ((L_strictMono s).monotone (le_max_right ..)))).trans h
    case neg j => exact (addMixed_B s i j).mono (add_le_add hx hy)
  case neg i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      rw [add_comm]
      exact (addMixed_B s j i).mono (add_le_add hy hx)
    case neg j =>
      simp only [U.add, B] at *
      rcases le_total i j with h|h
      · rw [max_eq_right h]
        exact (add_le_of_nonpos_left (hx.trans (neg_nonpos.mpr (L_pos ..).le))).trans hy
      · rw [max_eq_left h]
        exact (add_le_of_nonpos_right (hy.trans (neg_nonpos.mpr (L_pos ..).le))).trans hx

/-- Product upper bound, assuming the left factor nonnegative and right bounded above.
Left lower bound supplied as a bound for its negative. -/
def mulNN (lx ux uy : U) : U :=
  if ux.le zero then zero  -- left zero
  else match uy with
    | any => any
    | pos j => match ux with
      | pos i => pos (plus i j)
      | _ => any
    | zero => zero
    | neg j => match lx with
      | neg i => neg (-plus (-i) (-j))
      | _ => zero

theorem mulNN_B {lx ux uy : U} (hx : 0 ≤ x)
    (l : lx.B s (-x)) (u : ux.B s x) (v : uy.B s y) :
    (mulNN lx ux uy).B s (x*y) := by
  unfold mulNN
  split
  · next h =>
      rw [le_antisymm (u.weaken h) hx, zero_mul]
      exact le_refl _
  cases uy
  case any => trivial
  case pos j =>
    cases ux
    case pos i =>
      exact ((mul_le_mul_of_nonneg_left v hx).trans
        (mul_le_mul_of_nonneg_right u (L_pos ..).le)).trans (L_mul ..)
    all_goals trivial
  case zero => exact mul_nonpos_of_nonneg_of_nonpos hx v
  case neg j =>
    have h : x*y ≤ x * -L s j := mul_le_mul_of_nonneg_left v hx
    have hj := L_pos s j
    cases lx
    case neg i =>
      have hi : L s i ≤ x := neg_le_neg_iff.mp l
      rw [mul_neg] at h
      exact h.trans (neg_le_neg ((L_mul_lower s i j).trans
        (mul_le_mul_of_nonneg_right hi hj.le)))
    all_goals exact h.trans (mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr hj.le))

def mul (lx ux ly uy : U) : U :=
  if lx.le zero then mulNN lx ux uy
  else if ux.le zero then mulNN ux lx ly
  else (mulNN lx ux uy).max (mulNN ux lx ly)

theorem mul_B {lx ux ly uy : U}
    (h1 : lx.B s (-x)) (h2 : ux.B s x) (h3 : ly.B s (-y)) (h4 : uy.B s y) :
    (mul lx ux ly uy).B s (x*y) := by
  have hm (hx : x ≤ 0) : (mulNN ux lx ly).B s (x*y) := by
    rw [← neg_mul_neg]
    exact mulNN_B (neg_nonneg.mpr hx) (by rwa [neg_neg]) h1 h3
  unfold mul
  split
  · next h => exact mulNN_B (neg_nonpos.mp (h1.weaken h)) h1 h2 h4
  split
  · next h => exact hm (h2.weaken h)
  rcases le_total 0 x with hx|hx
  · exact (mulNN_B hx h1 h2 h4).max_left
  · exact (hm hx).max_right

/-- Reciprocal upper bound. -/
def inv (l u : U) : U :=
  match l with
  | neg i => pos (-i)
  | pos i =>
    match u with
    | neg _ => neg (-i)
    | zero => zero
    | _ => any
  | _ => if u.le zero then zero else any

theorem inv_B {l u : U} (h : l.B s (-x)) (h' : u.B s x) :
    (inv l u).B s x⁻¹ := by
  cases l
  case neg i =>
    have hi : L s i ≤ x := neg_le_neg_iff.mp h
    simp only [inv, B, L_neg]
    exact inv_anti₀ (L_pos ..) hi
  case pos i =>
    cases u
    case neg j =>
      have hp : 0 < -x := neg_pos.mpr (
        (show x ≤ -L s j from h').trans_lt (neg_neg_of_pos (L_pos ..)))
      simp only [inv, B, L_neg]
      have ht : (L s i)⁻¹ ≤ (-x)⁻¹ := inv_anti₀ hp h
      simpa only [inv_neg, neg_neg] using neg_le_neg ht
    case zero => exact inv_nonpos.mpr h'
    all_goals trivial
  all_goals
    simp only [inv]
    split
    · next h => exact inv_nonpos.mpr (h'.weaken h)
    · trivial

/-- Nonpositive difference test. For bounds `u` on x and `v` on −y.
Must avoid addition rounding loss; add nonpositive iff sum. -/
def nonpos (u v : U) : Bool := (u.add v).le zero

theorem B.nonpos (hx : u.B s x) (hy : v.B s (-y)) (h : nonpos u v) : x ≤ y :=
  sub_nonpos.mp ((hx.add hy).weaken h)

def negative (u : U) : Bool :=
  match u with
  | neg _ => true
  | _ => false

theorem B.negative (hx : u.B s x) (h : u.negative) : x < 0 := by
  cases u <;> simp [U.negative] at h
  exact lt_of_le_of_lt hx (neg_neg_of_pos (L_pos ..))

def sqrtU : U → U
  | any => any
  | pos i => pos (half i)
  | _ => zero

def sqrtL : U → U
  | neg i => neg (-half (-i))
  | _ => zero

theorem B.sqrtU (hx : u.B s x) : u.sqrtU.B s (√x) := by
  cases u
  case any => trivial
  case pos i => exact (sqrt_le_sqrt hx).trans (L_sqrt ..)
  case zero => exact (sqrt_eq_zero_of_nonpos hx).le
  case neg i =>
    simp only [B] at hx
    exact (sqrt_eq_zero_of_nonpos (hx.trans (neg_nonpos.mpr (L_pos ..).le))).le

theorem B.sqrtL (hx : u.B s (-x)) : u.sqrtL.B s (-√x) := by
  cases u
  case neg i =>
    exact neg_le_neg ((L_sqrt_lower ..).trans (sqrt_le_sqrt (neg_le_neg_iff.mp hx)))
  all_goals exact neg_nonpos.mpr (sqrt_nonneg _)

def expU : U → U
  | any => any
  | pos i => pos (if 0 < i then i+cap else 1)
  | zero => pos 0
  | neg i => pos (if 0 < i then -(i+cap) else 0)

/-- A lower bound supplied on x encoded as an upper bound on −x.
Reuse expU(-x) via inversion. -/
def expL (u : U) : U :=
  match u.expU with
  | pos i => neg (-i)
  | _ => zero

theorem B.expU (hx : u.B s x) : u.expU.B s (exp x) := by
  cases u
  case any => trivial
  case pos i =>
    simp only [U.expU, B]
    split
    · next h => rw [← L_exp s h]; exact exp_le_exp.mpr hx
    next h =>
      have hi : L s i ≤ 1 := (L_zero s) ▸ (L_strictMono s).monotone (le_of_not_gt h)
      -- Prefer inequality via log instead of numerical exp(1).
      rw [← le_log_iff_exp_le (L_pos ..)]
      exact le_trans hx (hi.trans (L_log_big s zero_lt_one))
  case zero =>
    simp only [U.expU, B, L_zero]
    exact exp_le_one_iff.mpr hx
  case neg i =>
    simp only [U.expU, B] at *
    split
    · next h =>
        rw [L_neg, ← L_exp s h, ← exp_neg]
        exact exp_le_exp.mpr hx
    rw [L_zero]
    exact exp_le_one_iff.mpr (hx.trans (neg_nonpos.mpr (L_pos ..).le))

theorem B.expL (hx : u.B s (-x)) : u.expL.B s (-exp x) := by
  have h := hx.expU
  unfold U.expL
  generalize u.expU = v at *
  cases v
  case pos i =>
    have he := inv_anti₀ (exp_pos _) (show exp (-x) ≤ L s i from h)
    rw [exp_neg, inv_inv] at he
    simpa only [B, L_neg] using neg_le_neg he
  all_goals exact neg_nonpos.mpr (exp_pos _).le

/-- Upper bound of log(L i). -/
def logPos (i : ℤ) : U :=
  if cap < i then pos (i-cap)
  else if cap < -i then neg (-i-cap)
  else if i < 0 then neg 0
  else if 0 < i then pos 1
  else zero

theorem logPos_B (s : Rate) (i : ℤ) : (logPos i).B s (log (L s i)) := by
  unfold logPos
  split
  · next h => exact (L_log s h).le
  split
  · next h =>
      simp only [B, ← L_log s h, L_log_neg, neg_neg, le_refl]
  split
  · next h =>
      have ht := L_log_big s (neg_pos.mpr h)
      rw [L_log_neg] at ht
      simpa only [B, L_zero, neg_neg] using neg_le_neg ht
  split
  · exact L_log_core s (by omega)
  rw [show i = 0 by omega, L_zero, log_one]
  exact le_refl _

def logU (l u : U) : U :=
  match u with
  | any => any
  | pos i => if l.negative then logPos i else (logPos i).max zero
  | _ => zero

def logL (l u : U) : U :=
  match l with
  | neg i => logPos (-i)
  | _ => if u.le zero then zero else any

theorem logU_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logU l u).B s (log x) := by
  cases u
  case any => trivial
  case zero => rw [le_antisymm hu h0, log_zero]; exact le_refl _
  case neg i => exact (not_le.mpr (hu.negative rfl) h0).elim
  case pos i =>
    simp only [logU]
    split
    · next h =>
        have hx : 0 < x := neg_neg_iff_pos.mp (hl.negative h)
        exact (logPos_B s i).mono (log_le_log hx hu)
    rcases h0.eq_or_lt with h0|h0
    · apply B.max_right
      rw [← h0, log_zero]
      exact le_refl _
    exact ((logPos_B s i).mono (log_le_log h0 hu)).max_left

theorem logL_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logL l u).B s (-log x) := by
  unfold logL
  cases l
  case neg i =>
    have h := neg_le_neg (log_le_log (L_pos ..) (neg_le_neg_iff.mp hl))
    rw [← L_log_neg] at h
    exact (logPos_B s (-i)).mono h
  all_goals
    dsimp only
    split
    · next h =>
        rw [le_antisymm (hu.weaken h) h0, log_zero, neg_zero]
        exact le_refl _
    trivial

end U
end

end OAI.NumberTheory.Beal.Rate.Ladder
