module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
import OAI.NumberTheory.Transcendence.Arith.Scl
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Statement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.TagTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Bank
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Sizing

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- An exponent for the resulting digit. -/
def D (C : ℕ) : ℕ := 100 * (C + 1)

/-- Choice of slack parameter and numerical hypotheses. -/
structure Size (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) where
  B : ℕ
  q_large : 1000000 ≤ Q.q
  q_le : Q.q ≤ B
  B_small : B ^ 500 ≤ s.b
  m_le : (s.m : ℝ) ≤ exp B
  poly_le : (s.m : ℝ) ^ C ≤ exp B
  width_le : (log s.m) ^ C ≤ B
  C_le : Q.C ≤ B
  c_lower : 1 / (B : ℝ) ≤ Q.c
  margin (d : Digit s) : Q.C + (log d.R) ^ C + log 2 ≤ (log d.R) ^ (D C)

private def slack (C m : ℕ) : ℕ := ⌈(log m) ^ (C + 5)⌉₊

private lemma slack_ok (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
      B₀ ≤ slack C m ∧
      Q.q ≤ slack C m ∧
      (slack C m) ^ 500 ≤ b ∧
      (m : ℝ) ≤ exp (slack C m) ∧
      (m : ℝ) ^ C ≤ exp (slack C m) ∧
      (log m) ^ C ≤ slack C m ∧
      Q.C ≤ slack C m ∧
      1 / (slack C m : ℝ) ≤ Q.c := by
  scl (deepen := 2) unfold [slack] only [sa.J_large, Q.c_pos]

private lemma margin_ok (c : ℝ) (C : ℕ) :
    ∀ᶠ m : ℝ in Filter.atTop, ∀ R : ℝ, (1 + log m) ^ 20 ≤ R →
      c + (log R) ^ C + log 2 ≤ (log R) ^ (D C) := by
  scl (deepen := 3) unfold [D]

lemma eventually_size (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C B₀ : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ sz : Size Q s C, B₀ ≤ sz.B := by
  filter_upwards [Scale.tendsto_b.eventually (slack_ok Q sa C B₀),
    Scale.tendsto_m_real.eventually (margin_ok Q.C C)] with s h mar
  obtain ⟨hle, hq', hb, hm, hp, hw, hC, hc⟩ := h s.m s.m_eq
  exact ⟨⟨slack C s.m, hq, hq', hb, hm, hp, hw, hC, hc,
    fun d => mar d.R d.R_lower⟩, hle⟩

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

/-- Instantiate clock parameters for any seed scale `M` within bounds. -/
def params : Params where
  q := Q.q
  m := s.m
  M := M
  B := sz.B
  q_lower := sz.q_large
  B_lower := sz.q_le
  m_lower := sz.B_small.trans s.b_le_m
  M_lower := lo
  m_upper := sz.m_le
  M_upper := hi.trans sz.poly_le

local notation "p" => sz.params lo hi

/-- All denominators can be cleared by β at the digit index. -/
lemma depth_le (d : Digit s) (hd : ¬ d.low) :
    (p).r * (p).d ≤ d.j := by
  have hj : s.N ≤ 2 * d.j := le_of_not_gt hd
  have h : 2 * ((p).r * (p).d) ≤ s.m * s.b ^ 2 := by
    dsimp only [Params.d, Params.r, params]
    scl only [sz.B_small, sz.q_large, sz.q_le]
  exact Nat.le_of_mul_le_mul_left (h.trans hj) (by decide)

lemma total_error (d : Digit s) (n nw nb : ℕ)
    (hw : nw ≤ s.m ^ C) (hb : nb ≤ (p).B ^ 3) :
    nw * (n * (nb * (p).tol)) ≤ n * (1 / d.R) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  dsimp only [Params.tol, params] at hb ⊢
  scl (deepen := 2) only [sz.q_large, sz.q_le, sz.poly_le, sz.m_le, hw, hb,
    d.R_upper, d.R_pos]

/-- Width after summing over bits and scaling (exp B allowance for the number of bits). -/
lemma width_packet (j : ℕ) :
    j * Q.c - (p).d * ((p).r * Q.c) + ((p).d + 1) * Q.C +
      ((((p).B : ℝ) ^ 2 + Job.widthGoal p ((p).r * Q.c)) + (p).B) ≤
    j * Q.c - sz.B := by
  change _ ≤ _ - ((p).B : ℝ)
  have h :
      ((p).d + 1) * Q.C + ((p).B : ℝ) ^ 2 + 2 * ((p).B : ℝ) +
          (p).m * ((p).B : ℝ) ^ 200 ≤ (p).m * ((p).r * Q.c) := by
    dsimp only [Params.d, Params.r, params]
    scl only [sz.q_large, sz.q_le, sz.c_lower, sz.C_le, s.m_ge]
  unfold Job.widthGoal
  linear_combination h

end

lemma bits_le_exp : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
  scl only [sz.q_large, sz.q_le]

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Packet

/-!
# Applying job results to seed packets

After bit decomposition and pad preparation, we have the inputs to all the jobs.
We explain, for one packet and one lane, how to use job results (one job per bit).
Scaling and summing over bits gives a packet correction with a tag-test guarantee
that **subtracting it zeroes out** the scaled packet in a neighborhood of horizontal
momentum 1. This uses not only job correctness, but also the bank property (a packet
vanishes outside its output sector and within the sector agrees with a product).

Job results will be obtained at some *later* state, so we allow for that already in
this file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Packet correction contract. Here `w` is the original packet signal (in one lane)
and `z` the correction. -/
structure Correct (Q : DigitPrime K) {s : Scale Q.q sa} (d : Digit s) (B : ℕ)
    {E : Type} (V : View Plane E) {ι : Type} [Finite ι]
    (lows : ι → Low Q E) (w z : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (z e) (d.j * Q.c - B)
  peel : (V.withLows lows).Knows Q.q (Q.red s.N ∘ z) (fun P => max (P 0) 0)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (P : Momentum) (h : P.ClockHoriz) :
    A.Pass s.m (t.eval (Q.β d.j • w - z)) P

/-- Inputs for a batch of jobs. -/
structure Batch (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) where
  sz : Size Q s C
  base : State
  bank : SeedBank K n base.E
  o : Sig n base.E (𝓞 K)
  valid : bank.Valid Q.q s.m C base.view o
  bits : Bits Q (sz.params valid.M_lower valid.M_upper) C s.b base.view n bank.x bank.Ux

lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  rw [Momentum.s, show axis = EuclideanSpace.single 0 1 by ext i; fin_cases i <;> simp]

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}

private lemma beta_tag_ne {k E : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E)
    (r : ℕ) : t.red (Q.β r) ≠ 0 := by
  apply ne_zero_of_dvd_ne_zero (pow_ne_zero r t.q_ne)
  rw [← Nat.cast_pow, ← map_natCast t.red]
  exact map_dvd _ (Q.red_eq_zero.mp (by rw [map_natCast, ZMod.natCast_self]))

namespace Batch

variable (b : Batch Q s C n)

/-- Clock parameters. -/
abbrev p : Params := b.sz.params b.valid.M_lower b.valid.M_upper

/-- Starting state for all the jobs. -/
abbrev start : State where
  E := b.base.E × b.bits.Fresh
  view := b.base.view.prod b.bits.fresh

/-- Log width allowance for the scale of low letters. -/
abbrev η : ℝ := b.p.r * Q.c

/-- One job. -/
def job (a : b.bank.W) (j : Fin n) (k : b.bits.Bit) :
    Job b.p (Q.β b.p.r) b.start.E where
  Ix := b.bank.Ix (b.bank.key a)
  Iy := b.bank.Iy a
  Iw := b.bank.Iw a
  triple := b.valid.sectors a
  Ux := b.bank.Ux (b.bank.key a)
  Uy := b.bank.Uy a
  wx := b.valid.x_wall _
  wy := b.valid.y_wall _
  y := b.bank.y a j ∘ Prod.fst
  bit := b.bits.bit (b.bank.key a) j k
  pad := b.bits.pad (b.bank.key a) j k
  bit_idem e := by
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> simp [h]

section
variable (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)

private lemma job_low (i : Fin b.p.B) :
    (b.job a j k).low i = (b.bits.low (b.bank.key a, j, k, i)).x :=
  funext fun _ => (b.bits.low_x ..).symm

lemma held : (b.job a j k).Held b.start.view := by
  refine ⟨(b.valid.holds_y a j).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1), ?_⟩
  have hb := b.bits.bit_held (b.bank.key a) j k
  have hp := b.bits.pad_held (b.bank.key a) j k
  intro l
  cases l with
  | bit => exact hb
  | pad i => exact hp i
  | low i => exact hb.map₂ (hp i) (fun x y => _ * x + y)

lemma small : (b.job a j k).Small b.η := by
  have le : (b.p.B : ℝ) ^ 2 ≤ (b.p.B : ℝ) ^ 3 := by
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast (le_trans (by decide) b.p.q_lower).trans b.p.B_lower
  refine ⟨fun e => (b.valid.width_y a j _).mono b.sz.width_le, fun l e => ?_⟩
  cases l with
  | bit =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    change WidthLE (b.bits.bit (b.bank.key a) j k e) _
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> rw [h]
    · exact .zero
    · exact WidthLE.one.mono (by positivity)
  | pad i =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    exact (b.bits.pad_width (b.bank.key a) j k i e).mono le
  | low i =>
    simp only [Job.letter, Letter.cost, Nat.cast_one, one_mul]
    rw [job_low]
    exact (b.bits.low_width _ _).mono (add_le_add le le_rfl)

end

variable {T : State}

/-- Low signals pulled to a later stage. -/
abbrev lows (f : Hom b.start T) (k : Bits.Idx b.bank.X n b.bits.Bit b.p) : Low Q T.E :=
  (b.bits.low k).comap f

/-- Passing back to initial labels. -/
def back (f : Hom b.start T) : T.E → b.base.E :=
  Prod.fst ∘ f

lemma base_le (f : Hom b.start T) : b.base.view.comap (b.back f) ≤ T.center :=
  fun _ _ _ h => (f.map h).1.1

/-- Chunk supplying the tag-one condition on a low letter. -/
private lemma chunk (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T)
    {k' : Type} [Field k'] {A : SpectralAlgebra k' s.m}
    (t : TagTest Q s A T.E) (ht : t.Good T.view (b.lows f)) :
    ∃ i : Fin b.p.B, ∀ P : Momentum,
      ↑(b.p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * b.p.b : ℝ) →
      A.Pass 1 (t.eval (((b.job a j k).comap f).low i)) P := by
  have hl := s.regL.subset (s.regL.core_subset t.mem)
  obtain ⟨i, hi⟩ := b.bits.cover t.l hl.1 hl.2
  refine ⟨i, fun P h₁ h₂ => ?_⟩
  have eq : (P.s.toReal : EReal) = P.s := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) h₂)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁)
  have h₄ : 4 * b.p.b ≤ 8 * b.p.b :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold Params.b; positivity)
  rw [← eq, EReal.coe_le_coe_iff] at h₁ h₂
  obtain ⟨mem, gap⟩ := hi _ h₁ (h₂.trans h₄)
  change A.Pass 1 (t.eval ((b.job a j k).low i ∘ f)) P
  rw [job_low]
  apply ht.low (b.bank.key a, j, k, i) eq.symm (interior_subset (mem _ _ _))
  rw [Low.dest, lows, Low.v_comap, b.bits.low_v,
    Momentum.coord_smul, coord_axis, ← eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  exact lt_trans (by norm_num) gap

/-- Peel input: pads are available after reading lows. -/
private lemma pads (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T) (i : Fin b.p.B) :
    (T.view.withLows (b.lows f)).center.Holds
      !₂[b.p.V, 0] (((b.job a j k).comap f).pad i) := by
  have at_pad := b.bits.pad_at (b.bank.key a) j k i
  rw [← b.bits.withLows_eq] at at_pad
  rw [show !₂[b.p.V, 0] = b.p.V • axis by ext i; fin_cases i <;> simp]
  exact at_pad.holds.pull (f := f) (by
    simp only [View.center_withLows, View.comap_withLows]
    exact View.withLows_mono _ f.map)

/-- Multiplier that clears the γ denominator (and applies the digit-index scaling). -/
abbrev u (d : Digit s) : 𝓞 K := Q.quotPow d.j b.p.r b.p.d

/-- Take the job results `r`, linearly combine and scale by `u`. -/
def combine (d : Digit s) (r : b.bits.Bit → 𝓞 K) : 𝓞 K :=
  b.u d * ∑ k, b.bits.c k * r k

/-- Endpoint cancellation: write scaled packet minus correction as a linear combination
of errors, one for agreement in the seed bank and one per job. -/
private lemma endpoint_identity
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K) :
    Q.β d.j • (b.bank.w a j ∘ b.back f) - (b.combine d ∘ r) =
      Q.β d.j •
        ((b.bank.w a j - b.bank.x (b.bank.key a) j * b.bank.y a j) ∘ b.back f) +
      b.u d • ∑ k, b.bits.c k •
        (fun e => Q.β b.p.r ^ b.p.d *
          ((b.job a j k).bit (f e) * b.bank.y a j (b.back f e)) - r e k) := by
  have hu : b.u d * Q.β b.p.r ^ b.p.d = Q.β d.j :=
    Q.quotPow_mul (b.sz.depth_le _ _ d hd)
  funext e
  have rep : (∑ k, b.bits.c k * (b.job a j k).bit (f e)) =
      b.bank.x (b.bank.key a) j (b.back f e) :=
    b.bits.rep _ _ _
  simp only [combine, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
  have rearr (c g x y z : 𝓞 K) : c * (g * (x * y) - z) = g * ((c * x) * y) - c * z := by
    ring
  simp_rw [rearr]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, rep, ← hu]
  ring

/-- Packet correctness in a later state. -/
lemma correct
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K)
    (hr : ∀ k, ((b.job a j k).comap f).Success T.view b.η (fun e => r e k)) :
    Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) (b.combine d ∘ r) where
  width e := .mono ((Q.width_quotPow _ _ _).mul (WidthLE.sum_of_card
      (fun k _ => (b.bits.c_width k).mul ((hr k).width e)) (Finset.card_univ (α := b.bits.Bit) ▸
        le_trans (by exact_mod_cast b.bits.card_le) b.sz.bits_le_exp)))
    (b.sz.width_packet b.valid.M_lower b.valid.M_upper d.j)
  peel := by
    let : Fact (Nat.Prime b.p.q) := ⟨Q.prime_q⟩
    refine ((View.Knows.sum_apply (s := Finset.univ) fun k _ => ((hr k).peel s.N (Q.red s.N) _
      (View.center_mono (View.le_withLows ..)) (b.pads a j k f)).const_mul
      (Q.red s.N (b.bits.c k))).const_mul (Q.red s.N (b.u d))).congr
      fun e => by simp [combine] <;> rfl
  tag {k'} _ {A} t ht P h := by
    have avail := ht.available.project (b.base_le f)
    choose i hi using (fun k => b.chunk a j k f t ht)
    have jobPass := fun k => (hr k).tag k' A t.toCoreTest ht.available
      (beta_tag_ne t _) (i k) (hi k)
    by_cases hp : (b.bank.Iw a).Endpoint P
    · rw [b.endpoint_identity d hd]
      simp only [map_add, CoreTest.eval_smul, map_sum]
      exact ((b.valid.agree _ avail a j P hp).smul _).add
        ((A.pass_sum fun k _ => ((jobPass k).1 P hp).smul _).smul _)
    · rw [show b.combine d ∘ r = b.u d • ∑ k, b.bits.c k • (fun e => r e k)
          from funext fun e => by simp [combine]]
      simp only [map_sub, CoreTest.eval_smul, map_sum]
      exact ((b.valid.localize _ avail a j P h hp).smul _).sub
        ((A.pass_sum fun k _ => ((jobPass k).2 P h hp).smul _).smul _)

end Batch

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end

end

/-!
# Merging the corrected packets

Given corrections for every lane of every packet, we form the output signal. We need
to scramble (label-dependent lane permutation) just as for the original packets.

* Widths don't depend on the number of lanes. There is enough slack for summing over packets.
* The knowledge assertion at profile positive-part-of-horizontal is preserved
  under scrambling because the controlling permutation is held far away.
* For tags, the corrected packets pass tag m around horizontal frequency 1 (the
  `ClockHoriz` band). This allows for a small shift induced by the control signal,
  so we still get tag m at horizontal frequency 1.

Thus these outputs work in a full digit (assuming remaining inputs like price controls).
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} {V : View Plane E}

/-! ### Scrambling -/

section

variable {π : E → Equiv.Perm (Fin n)}
local notation "far" => (1000 : ℝ) • axis
local notation "far'" => (-1000 : ℝ) • axis

/-- If X + Y = Z on momenta and the output horizontal is near 1, either
X pairs high with one of our two distant sites, or Y is in the clock band.
First pass a closed condition to the limit. -/
private lemma trichotomy_aux {X Y Z : Momentum} (h : X.SumsTo Y Z) :
    (↑(1 : ℝ) ≤ X.coord far ∨ ↑(1 : ℝ) ≤ X.coord far') ∨ Y.ClockHoriz ∨
      (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s) := by
  unfold Momentum.ClockHoriz
  refine h.induction ?_ ?_
  · simp only [Set.ofPred_or, Set.ofPred_and]
    repeat' first
      | apply IsClosed.union
      | apply IsClosed.inter
      | apply isClosed_le <;> fun_prop
  · intro x y
    rw [Momentum.of_s, Momentum.of_s]
    simp only [Momentum.of_coord, real_inner_smul_left, axis_inner,
      PiLp.add_apply, EReal.coe_le_coe_iff]
    refine or_iff_not_imp_left.mpr fun hX => or_iff_not_imp_right.mpr fun hZ => ?_
    push Not at hX hZ
    constructor <;> linarith

private lemma pass_scramble {m : ℕ} {k : Type} [Field k] {A : SpectralAlgebra k m}
    {t : CoreTest K A E} (ht : t.Available V)
    (hpos : V.center.Holds far π) (hneg : V.center.Holds far' π)
    (x : Sig n E (𝓞 K))
    (hx : ∀ j (P : Momentum), P.ClockHoriz → A.Pass m (t.eval (x j)) P)
    (i : Fin n) {Z : Momentum} (hz : Z.s = 1) :
    A.Pass m (t.eval (scramble π x i)) Z := by
  rw [scramble_apply_eq_sum, map_sum]
  refine A.pass_sum fun j _ => ?_
  rw [map_mul]
  intro hfail
  obtain ⟨X, hX, Y, hY, h, _⟩ := A.spec_mul hfail
  have not_high (u : Plane) (hπ : V.center.Holds u π) (hu : ↑(1 : ℝ) ≤ X.coord u) :
      False :=
    have he : V.center.Holds u (permEntry (𝓞 K) π i j) :=
      hπ.map (fun σ => if j = σ.symm i then 1 else 0)
    ht.pass he (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hu) hX
  rcases trichotomy_aux h with (high | high) | hY' | bad
  · exact not_high _ hpos high
  · exact not_high _ hneg high
  · exact hx _ _ hY' hY
  · rw [hz, ← EReal.coe_one] at bad
    simp only [EReal.coe_le_coe_iff] at bad
    norm_num at bad

private lemma knows_scramble {q : ℕ} {R : Type} [CommRing R] [Finite R]
    (hpos : V.center.Holds far π) {x : Sig n E R}
    (hx : ∀ j, V.Knows q (x j) (fun P => max (P 0) 0)) (i : Fin n) :
    V.Knows q (scramble π x i) (fun P => max (P 0) 0) := by
  rw [scramble_apply_eq_sum]
  refine View.Knows.sum (fun j _ => ?_)
  have he : V.center.Holds far (permEntry R π i j) :=
    hpos.map (fun σ => if j = σ.symm i then 1 else 0)
  refine (View.Knows.of_holds_single he).mul (hx j) ?_
  intro P Q
  rw [real_inner_smul_left, axis_inner, PiLp.add_apply]
  grind

end

/-! ### Merge -/

variable {sa : ScaleParams} {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {s : Scale Q.q sa} {C : ℕ} {F : Profile}

/-- Merge the corrected packets to make a full digit. This is applied in the final
state, so all the data (including seed bank) should already be pulled to that state.
Price controls (birth and standalone saturation) and properties of the lows are
checked separately. -/
theorem merge [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (sz : Size Q s C)
    (d : Digit s) (hd : ¬ d.low)
    (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (o i e) ((Real.log d.R) ^ C))
    (bank : SeedBank K n E)
    (valid : bank.Valid Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (D C)))
    (birth : H.center V + charge lows ≤
      J.center (V.withLows lows) + n * ((D C : ℝ) / d.R))
    (sat : Saturation Q J (D C) d F (V.withLows lows) o) :
    ∃ z, FullDigit Q H J (D C) d F V lows o z := by
  have hz : Q.β d.j • o - ∑ a, scramble (bank.perm a) (corr a) =
      ∑ a, scramble (bank.perm a) (Q.β d.j • bank.w a - corr a) := by
    rw [valid.eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rfl
  refine ⟨Q.β d.j • o - ∑ a, scramble (bank.perm a) (corr a), low, fun i e => ?_,
    fun t good i P hP hs => ?_, birth, fun i => ?_, sat⟩
  · have wt : WidthLE (∑ a, scramble (bank.perm a) (corr a) i e) (d.j * Q.c - sz.B + sz.B) :=
      WidthLE.sum_of_card (fun a _ => (hc a _).width e) <| by
        simpa using (Nat.cast_le.2 valid.card_W).trans (by exact_mod_cast sz.poly_le)
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hd, ite_false, one_mul]
    refine (((Q.width_β d.j).mul (height i e)).sub wt).mono ?_
    have := pow_nonneg (zero_le_one.trans d.one_le_log_R) C
    rw [sub_add_cancel, max_eq_left (by linarith [Q.C_pos])]
    linarith [sz.margin d]
  · rw [hz, Finset.sum_apply, map_sum]
    exact SpectralAlgebra.pass_sum _ fun a _ => pass_scramble good.available (valid.perm_pos a)
      (valid.perm_neg a) _ (fun j => (hc a j).tag t good) i (by simpa using hs)
  · refine (View.Knows.sum (s := .univ) fun a _ => knows_scramble ((valid.perm_pos a).mono
      (View.center_mono (View.le_withLows ..))) (fun j => (hc a j).peel) i).neg.weaken hF.le
      |>.congr fun e => ?_
    simp [Finset.sum_apply, map_sum, scramble_apply]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
