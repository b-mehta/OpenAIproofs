module

public import OAI.NumberTheory.ABC.Effective.Criterion
public import OAI.NumberTheory.ABC.Effective.Fold.Network
public import OAI.NumberTheory.ABC.Effective.Price.Obstruction
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.ABC.Assembly.Decode
import OAI.NumberTheory.ABC.Assembly.Split
import OAI.NumberTheory.ABC.Polar
import OAI.NumberTheory.ABC.Decoder.Main
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.ABC.Polar.Signs
import OAI.NumberTheory.Transcendence.Arith.Scl
public import OAI.NumberTheory.ABC.Effective.Statement
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.ABC.Rational.ProbesGrouping
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import OAI.NumberTheory.ABC.Effective.Fold.SimultaneousTransport
import OAI.NumberTheory.ABC.Effective.Price.RepeatedTarget
public import Mathlib
import OAI.NumberTheory.ABC.Effective.Rational.Deduction
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing

section
-- merged from OAI.NumberTheory.ABC.Effective.Assembly

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC Decoder Transport ABC.Assembly
open Real

/-! ## Multiplicity parameters -/

private theorem fits (p : Params) : Fits p.σ p.T p.q := by
  have ht : p.σ.gamma * p.σ.n * p.q = (p.T : ℝ) := by
    simp only [Params.σ, Scale.gamma, Nat.cast_pow]
    exact p.T_eq.symm
  refine ⟨by scl only [p.bounds], ?_, ht.le, ?_⟩
  · exact (Nat.cast_le.mp p.T_lo).trans (Nat.le_self_pow (by decide) _)
  · rw [mul_assoc 2, mul_assoc 2, ht]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

/-! ## Channels -/

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (e : Example p K)
variable (A : Fin p.σ.n → e.Axis → ℤ)

private theorem signs :
    ∃ A : Fin p.σ.n → e.Axis → ℤ, (∀ j x, |A j x| = 1) ∧ Polar.Moments A := by
  refine Polar.signs p.Q p.two_le_Q ?_ _ _ e.axis_bound ?_
  · obtain ⟨l, hl⟩ := p.k_pow
    exact ⟨l * 3, by rw [Params.Q, hl, pow_mul]⟩
  · exact dvd_of_eq (pow_mul _ _ _).symm

/-- Signed input encoding. -/
private def y (i : p.Label) (j : Fin p.σ.n) := ∑ x, A j x * e.z i x

private theorem y_le (sgn : ∀ j x, |A j x| = 1)
    (i : p.Label) {a : ℝ} (hz : ∀ x, |(e.z i x : ℝ)| ≤ exp a) (j : Fin p.σ.n) :
    |(y e A i j : ℝ)| ≤ p.Q * exp a := by
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(A j x : ℝ) * e.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : e.Axis, exp a := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, sgn, Int.cast_one, one_mul]
      exact hz _
    _ = Fintype.card e.Axis * exp a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.axis_bound) (exp_pos _).le

variable {P : PacketSys (G p.s ℤ)}

private theorem network (fold : Fold.SimultaneousTransport) (sgn : ∀ j x, |A j x| = 1)
    (strong : P.Strong p.σ.a p.q) :
    Nonempty (Fold.Network p P (y e A)) := by
  apply fold _ _ _ strong
  · intro j
    apply (y_le e A sgn _ e.z_none j).trans
    scl only [p.bounds]
  · intro ℓ j
    apply (y_le e A sgn _ (e.z_some ℓ) j).trans
    scl only [p.bounds]
  · intro ℓ j
    rw [y, y, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (e.z_congr ℓ x) _

/-! ## Price data -/

variable {e A}
variable (net : Fold.Network p P (y e A))

open Classical in
private def data : Cost.Data K p.σ p.Label where
  toLooseProbeData := e.toLooseProbeData
  D := net.D
  Minus := Box p.s net.start
  Plus := Box p.s net.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.size_minus
  size_plus := net.size_plus
  R i j := net.leg i j * net.via
  det_ne i j := ((net.via_good i).trans (net.leg_good i j)).det_ne
  small i j row col := by
    rw [e.controlled.height]
    refine (((net.via_good i).trans (net.leg_good i j)).row.mono ?_).entry_le row col
    exact le_of_eq (by ring)

private theorem decodable (mom : Polar.Moments A)
    (strong : P.Strong p.σ.a p.q)
    (robust : ∀ (l : ℕ) [Fact l.Prime], (P l).Robust p.σ.a p.q)
    (f : Fin p.σ.N → p.Label) :
    ((data net).restrict f).Decodable := by
  have hs : (p.s : ℝ) ≤ p.σ.S := le_rfl
  obtain ⟨b, size⟩ := packet_size strong
  have decode := masked_decode Polar.polar hs (fits p) mom P robust (Box.val (L := net.hub))
  have decomp := split_of_composition (net.via_good none) (fun i => net.leg_good (f i))
  refine ⟨b, (e.cert.and_eventually (size.and (decode.and decomp))).mono ?_⟩
  rintro l ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : ((data net).restrict f).Residue l := {
    red
    V := (P l).V
    B := (P l).B
    aspect := packet_aspect hs (strong l)
    «π» := (P l).π
    Fminus := fun m => (P l).F (Box.val m)
    Fplus := fun i j m => (P l).F (Box.val m * central p.s (y e A (f i) j))
    proj_minus := fun _ => (P l).left_inv _
    proj_plus := fun _ _ _ => (P l).left_inv _
    split := split
    decode := dec (fun i => e.z (f i)) fun target => by
      -- Certificates pull back along f.
      obtain ⟨g, deg, jet, targetJet⟩ := cert (f target)
      exact ⟨g, deg, fun i => jet (f i), targetJet⟩ }
  exact ⟨inst, witness, sz⟩

/-- Deduce the one-target criterion from folding and the price obstruction. -/
public theorem criterion_of_transport (fold : Fold.SimultaneousTransport)
    (price : Price.Obstruction) : Criterion := by
  intro p K _ _ e
  obtain ⟨A, sgn, mom⟩ := signs e
  obtain ⟨P, strong, robust⟩ := Decoder.decoder p.s (by scl only [p.s_lo]) p.σ.a
    p.σ.a_pos p.σ.a_le p.q (by scl only [p.bounds])
  obtain ⟨net⟩ := network e A fold sgn strong
  refine price p (data net) e.controlled net.size ?_ (decodable net mom strong robust)
  intro ℓ j
  change red ℓ (net.leg (some ℓ) j * net.via) = red ℓ (net.leg none j * net.via)
  rw [red_mul, red_mul, net.leg_cong]

end OAI.NumberTheory.ABC.Effective.Assembly
end

end

section
-- merged from OAI.NumberTheory.ABC.Effective.OptimalMultiplier

public section

namespace OAI.NumberTheory.ABC.Effective

open Real
open OAI.NumberTheory.ABC.Rational.Probes (radical_pos)

variable {δ : ℝ} {t : RawTriple}

lemma Admissible.c_pos (ht : Admissible t) : 0 < t.2.2 :=
  ht.2.2.1 ▸ add_pos ht.1 ht.2.1

private lemma rad_pos (n : ℕ) : 0 < (radical n : ℝ) :=
  Nat.cast_pos.mpr (radical_pos _)

private lemma denom_pos (n : ℕ) (δ : ℝ) :
    0 < (radical n : ℝ) ^ (1 + δ) :=
  rpow_pos_of_pos (rad_pos _) _

lemma ratio_pos (δ : ℝ) (ht : Admissible t) : 0 < ratio δ t :=
  div_pos (Nat.cast_pos.mpr ht.c_pos) (denom_pos _ _)

private lemma ratio_le_iff {C : ℝ} :
    ratio δ t ≤ C ↔ (t.2.2 : ℝ) ≤ C * (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ) :=
  div_le_iff₀ (denom_pos _ _)

/-! ## A finite, attained optimum below the threshold -/

lemma mem_candidates {n : ℕ} :
    t ∈ candidates n ↔ Admissible t ∧ t.2.2 < n := by
  simp only [candidates, List.mem_filter, List.mem_flatMap, List.mem_range,
    List.mem_map, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hab := h.1.2.2.1
  exact ⟨t.1, by omega, t.2.1, by omega, by rw [hab]⟩

lemma mem_candidates_cutoff : t ∈ candidates (cutoff δ) ↔ t ∈ cut δ :=
  mem_candidates

lemma finite_cut (δ : ℝ) : (cut δ).Finite :=
  (candidates (cutoff δ)).finite_toSet.subset (fun _ => mem_candidates_cutoff.mpr)

private lemma two_lt_cutoff (δ : ℝ) : 2 < cutoff δ :=
  Nat.le_pow (show 0 < heightThreshold (eta δ) from pow_pos (by decide) _)

/-- The cutoff set contains (1, 1, 2). -/
lemma seed_mem (δ : ℝ) : (1, 1, 2) ∈ cut δ :=
  ⟨by decide, two_lt_cutoff δ⟩

/-- The supremum is attained. -/
theorem isGreatest_optimum (δ : ℝ) : IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  have hne : (cut δ).Nonempty := ⟨_, seed_mem _⟩
  have hf := (finite_cut δ).image (ratio δ)
  exact ⟨(hne.image _).csSup_mem hf, fun _ => le_csSup hf.bddAbove⟩

lemma ratio_le_optimum (ht : t ∈ cut δ) : ratio δ t ≤ optimum δ :=
  (isGreatest_optimum δ).2 (Set.mem_image_of_mem _ ht)

lemma optimum_pos (δ : ℝ) : 0 < optimum δ :=
  (ratio_pos δ (seed_mem δ).1).trans_le (ratio_le_optimum (seed_mem δ))

lemma optimum_lt_cutoff (hδ : 0 < δ) : optimum δ < (cutoff δ : ℝ) := by
  obtain ⟨t, ht, e⟩ := (isGreatest_optimum δ).1
  calc
    optimum δ = ratio δ t := e.symm
    _ ≤ (t.2.2 : ℝ) := div_le_self (Nat.cast_nonneg _)
      (one_le_rpow (Nat.one_le_cast.mpr (radical_pos _)) (by positivity))
    _ < _ := Nat.cast_lt.mpr ht.2

/-! ## Strict comparison from the logarithmic bound -/

lemma ratio_seed (δ : ℝ) : ratio δ (1, 1, 2) = (2 : ℝ) ^ (-δ) := by
  simp only [ratio, one_mul, radical, Nat.prime_two.primeFactors,
    Finset.prod_singleton, id_eq, Nat.cast_ofNat]
  simpa using (rpow_sub (show (0 : ℝ) < 2 by norm_num) 1 (1 + δ)).symm

private lemma log_ratio (δ : ℝ) (ht : Admissible t) :
    log (ratio δ t) =
    log t.2.2 - (1 + δ) * log (radical (t.1 * t.2.1 * t.2.2)) := by
  rw [ratio, log_div (Nat.cast_pos.mpr ht.c_pos).ne' (denom_pos _ _).ne',
    log_rpow (rad_pos _)]

private lemma height_ge {c : ℕ} (h : cutoff δ ≤ c) :
    (heightThreshold (eta δ) : ℝ) ≤ log c := by
  have h3 : (1 : ℝ) ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  have hN : 0 < (cutoff δ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_lt_cutoff δ))
  refine le_trans ?_ (log_le_log hN (Nat.cast_le.mpr h))
  rw [cutoff, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h3

private lemma log_two_lt {η : ℝ} (hη : 0 < η) :
    log 2 < (heightThreshold η : ℝ) * η := by
  have hexp : ⌈64000 / η⌉₊ ≤ heightThreshold η := calc
    _ ≤ wittLength η := Nat.lt_two_pow_self.le
    _ ≤ (wittLength η) ^ 50 := Nat.le_pow (by decide)
    _ ≤ digitCount η := Nat.lt_two_pow_self.le
    _ ≤ (digitCount η) ^ 3 := Nat.le_pow (by decide)
    _ ≤ heightThreshold η := Nat.lt_two_pow_self.le
  calc
    log 2 < 64000 := (log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
    _ ≤ _ := (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hexp))

private lemma discount (hδ : 0 < δ) (H : ℝ) :
    H - (1 + δ) * ((1 - eta δ) * H) = -δ * (H * eta δ) := by
  unfold eta
  field_simp
  ring

/-- Strict comparison for triples at or above the cutoff, as in the paper's deduction
of Theorem A from Theorem B. -/
theorem ratio_lt_seed_of_cutoff_le (hB : LogRadicalBound) (hδ : 0 < δ)
    (ht : Admissible t) (h : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) := by
  have hη : 0 < eta δ := div_pos hδ (by positivity)
  have half : eta δ < 1 / 2 := by
    rw [eta, div_lt_iff₀ (by positivity)]
    linarith only
  have hR := hB _ hη half _ _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (height_ge h)
  apply (log_lt_log_iff (ratio_pos _ ht) (ratio_pos _ (seed_mem δ).1)).mp
  rw [log_ratio _ ht, ratio_seed, log_rpow (by norm_num)]
  calc
    _ < log t.2.2 - (1 + δ) * ((1 - eta δ) * log t.2.2) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_left hR (by positivity)) _
    _ = -δ * (log t.2.2 * eta δ) := discount hδ _
    _ < -δ * log 2 := mul_lt_mul_of_neg_left
      ((log_two_lt hη).trans_le (mul_le_mul_of_nonneg_right (height_ge h) hη.le))
      (neg_neg_of_pos hδ)

/-! ## The least multiplier and the bound -/

lemma ratio_lt_optimum (hB : LogRadicalBound) (hδ : 0 < δ)
    (ht : Admissible t) (h : cutoff δ ≤ t.2.2) :
    ratio δ t < optimum δ :=
  (ratio_lt_seed_of_cutoff_le hB hδ ht h).trans_le (ratio_le_optimum (seed_mem δ))

lemma ratio_le_optimum_of_admissible (hB : LogRadicalBound) (hδ : 0 < δ) (ht : Admissible t) :
    ratio δ t ≤ optimum δ := by
  rcases lt_or_ge t.2.2 (cutoff δ) with h | h
  · exact ratio_le_optimum ⟨ht, h⟩
  · exact (ratio_lt_optimum hB hδ ht h).le

/-- The finite optimum is the least multiplier. -/
theorem isLeast_optimum (hB : LogRadicalBound) (hδ : 0 < δ) :
    IsLeast (multipliers δ) (optimum δ) := by
  constructor
  · exact fun _ _ _ ht => ratio_le_iff.mp (ratio_le_optimum_of_admissible hB hδ ht)
  · intro C hC
    obtain ⟨⟨a, b, c⟩, ht, e⟩ := (isGreatest_optimum δ).1
    rw [← e]
    exact ratio_le_iff.mpr (hC a b c ht.1)

/-- The cutoff is itself a valid multiplier. -/
theorem cutoff_mem_multipliers (hB : LogRadicalBound) (hδ : 0 < δ) :
    (cutoff δ : ℝ) ∈ multipliers δ :=
  fun _ _ _ ht => ratio_le_iff.mp
    ((ratio_le_optimum_of_admissible hB hδ ht).trans (optimum_lt_cutoff hδ).le)

end OAI.NumberTheory.ABC.Effective
end

end

section
-- merged from OAI.NumberTheory.ABC.Effective.Search

/-!
# Finding the optimal multiplier and all maximizing triples

Ceiling division gives the Witt length exactly. Raising the ratios to
the denominator of the exponent allows integer comparisons that preserve
ties. The strict inequality beyond the cutoff ensures that the search
finds all maximizers.
-/

public section

namespace OAI.NumberTheory.ABC.Effective

variable {p q : ℕ} {t : RawTriple}

/-! ## Inputs and threshold -/

theorem rat_pos_num_den (δ : ℚ) (hδ : 0 < δ) :
    0 < δ.num.natAbs ∧ 0 < δ.den ∧ (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den := by
  have h := Rat.num_pos.mpr hδ
  refine ⟨Int.natAbs_pos.mpr h.ne', δ.den_pos, ?_⟩
  rw [Rat.cast_def, ← Int.cast_natCast δ.num.natAbs, Int.natAbs_of_nonneg h.le]

private lemma ceil_div_eq (n : ℕ) (hp : 0 < p) :
    ⌈(n : ℝ) / p⌉₊ = (n + p - 1) / p := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀' (by positivity), ← Nat.cast_mul, Nat.cast_le,
    ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hp]

/-- Threshold computed exactly. Indeed, for δ = p/q, we have
64000/η = 64000 (q + 2p)/p. -/
theorem threshold_eq (hp : 0 < p) (hq : 0 < q) :
    threshold p q = cutoff ((p : ℝ) / q) := by
  have h : 64000 / eta ((p : ℝ) / q) = ((64000 * (q + 2 * p) : ℕ) : ℝ) / p := by
    unfold eta
    push_cast
    field_simp
  simp only [cutoff, heightThreshold, digitCount, wittLength, h, ceil_div_eq _ hp, threshold]

/-! ## Exact comparison -/

private lemma den_pos (p q : ℕ) (t : RawTriple) : 0 < (powerCode p q t).2 :=
  pow_pos (ABC.Rational.Probes.radical_pos _) _

lemma pow_ratio (p : ℕ) (hq : 0 < q) (t : RawTriple) :
    ratio ((p : ℝ) / q) t ^ q =
      ((powerCode p q t).1 : ℝ) / (powerCode p q t).2 := by
  have h : (1 + (p : ℝ) / q) * q = ((p + q : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  simp only [ratio, powerCode, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    h, Real.rpow_natCast, Nat.cast_pow]

private lemma ratio_nonneg (δ : ℝ) (t : RawTriple) : 0 ≤ ratio δ t :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exact comparison using q-th powers (in particular, ties are detectable). -/
theorem compareLE_iff (p : ℕ) (hq : 0 < q) (t u : RawTriple) :
    compareLE p q t u = true ↔ ratio ((p : ℝ) / q) t ≤ ratio ((p : ℝ) / q) u := by
  have hden (v : RawTriple) : 0 < ((powerCode p q v).2 : ℝ) :=
    Nat.cast_pos.mpr (den_pos p q v)
  rw [← pow_le_pow_iff_left₀ (ratio_nonneg _ _) (ratio_nonneg _ _) hq.ne',
    pow_ratio _ hq, pow_ratio _ hq, div_le_div_iff₀ (hden _) (hden _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact decide_eq_true_iff

/-! ## All maximizers -/

private lemma mem_winners_cut (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      t ∈ cut ((p : ℝ) / q) ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  simp only [winners, threshold_eq hp hq, List.mem_filter, List.all_eq_true,
    mem_candidates_cutoff, compareLE_iff _ hq]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
    refine ⟨ht, (ratio_le_optimum ht).antisymm ?_⟩
    rw [← e]
    exact h u hu
  · rintro ⟨ht, e⟩
    exact ⟨ht, fun _ hu => (ratio_le_optimum hu).trans_eq e.symm⟩

lemma winners_ne_nil (hp : 0 < p) (hq : 0 < q) : winners p q ≠ [] := by
  obtain ⟨t, ht, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
  exact List.ne_nil_of_mem ((mem_winners_cut hp hq).mpr ⟨ht, e⟩)

/-- The logarithmic bound ensures that the search captures every triple attaining the optimum. -/
theorem mem_winners_global (hB : LogRadicalBound) (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      Admissible t ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  rw [mem_winners_cut hp hq]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨ht, e⟩
    refine ⟨⟨ht, lt_of_not_ge ?_⟩, e⟩
    exact fun h => (ratio_lt_optimum hB (by positivity) ht h).ne e

/-! ## Decoding -/

/-- Dyadic decoding by an integer nth root of a floor. -/
theorem dyadic_eq (hq : 0 < q) (v : ℕ × ℕ) (hv : 0 < v.2)
    {x : ℝ} (hx : 0 ≤ x) (e : x ^ q = (v.1 : ℝ) / v.2) (n : ℕ) :
    dyadic q v n = ⌊x * 2 ^ n⌋₊ := by
  refine eq_of_forall_le_iff fun k => ?_
  have h : 0 ≤ x * 2 ^ n := by positivity
  rw [dyadic, Nat.le_nthRoot_iff hq.ne', Nat.le_div_iff_mul_le hv, Nat.le_floor_iff h,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h hq.ne', mul_pow, e,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_cast

/-- `maximumPower` exactly represents the optimum. -/
theorem maximumPower_spec (hp : 0 < p) (hq : 0 < q) :
    let δ := (p : ℝ) / q
    let v := maximumPower p q
    0 < v.2 ∧
    optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
    optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
    ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊ := by
  intro δ v
  let t := (winners p q).headD (1, 1, 2)
  have ht : t ∈ winners p q := by
    dsimp only [t]
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (winners_ne_nil hp hq)]
    exact List.head_mem _
  have hv : 0 < v.2 := den_pos p q t
  have e : optimum δ ^ q = (v.1 : ℝ) / v.2 := by
    rw [← ((mem_winners_cut hp hq).mp ht).2]
    exact pow_ratio p hq t
  refine ⟨hv, e, ?_, dyadic_eq hq v hv (optimum_pos _).le e⟩
  rw [← e, Real.pow_rpow_inv_natCast (optimum_pos _).le hq.ne']

end OAI.NumberTheory.ABC.Effective
end

end

section
-- merged from OAI.NumberTheory.ABC.Effective.PrimitiveRecursion

/-!
# Primitive recursiveness of the finite search

With mathlib's product and list encodings, the threshold, maximizing list,
exact power and dyadic approximation are all primitive recursive.
We compute the radical by a bounded product over prime divisors.
-/

public section

namespace OAI.NumberTheory.ABC.Effective

open Primrec

/-! ## Arithmetic -/

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma primrec_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
  (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq
    (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

/-- Primitive recursiveness by bounded search for the greatest common divisor. -/
lemma primrec_gcd : Primrec₂ Nat.gcd := by
  have h : PrimrecRel fun (x : ℕ × ℕ) k => k ∣ x.1 ∧ k ∣ x.2 :=
    (primrec_dvd.comp snd (fst.comp fst)).and (primrec_dvd.comp snd (snd.comp fst))
  exact Primrec₂.mk ((nat_findGreatest (nat_add.comp fst snd) h).of_eq fun ⟨a, b⟩ =>
    Nat.findGreatest_eq_iff.mpr ⟨by rcases a with _ | a <;> grind [Nat.gcd_le_left],
      fun _ => ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩, fun k hlt _ hk =>
        hlt.not_ge (Nat.le_of_dvd (by grind [Nat.gcd_pos_iff]) (Nat.dvd_gcd hk.1 hk.2))⟩)

private lemma primrec_coprime : PrimrecRel Nat.Coprime :=
  Primrec.eq.comp (primrec_gcd.comp fst snd) (const 1)

lemma primrec_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun (m n : ℕ) => m ∣ n → m = 1 :=
    ((primrec_dvd.comp fst snd).not.or (Primrec.eq.comp fst (const 1))).of_eq
      (fun _ => imp_iff_not_or.symm)
  exact ((nat_le.comp (const 2) Primrec.id).and (h.forall_lt.comp Primrec.id Primrec.id)).of_eq
    (fun _ => Nat.prime_def_lt.symm)

private lemma primrec_prod : Primrec (List.prod : List ℕ → ℕ) := by
  have h : Primrec₂ fun (_ : List ℕ) (x : ℕ × ℕ) => x.1 * x.2 :=
    nat_mul.comp (fst.comp snd) (snd.comp snd)
  exact (list_foldr Primrec.id (const 1) h).of_eq (fun _ => List.prod_eq_foldr.symm)

/-- Primitive recursive by bounded enumeration of candidate prime factors. -/
theorem primrec_radical : Primrec radical := by
  have h : PrimrecRel fun p n : ℕ => p.Prime ∧ p ∣ n ∧ n ≠ 0 :=
    (primrec_prime.comp fst).and
      ((primrec_dvd.comp fst snd).and (Primrec.eq.comp snd (const 0)).not)
  refine (primrec_prod.comp (h.listFilter.comp (list_range.comp succ) Primrec.id)).of_eq ?_
  intro n
  let l := (List.range (n + 1)).filter fun p => decide (p.Prime ∧ p ∣ n ∧ n ≠ 0)
  change l.prod = radical n
  have hn : l.Nodup := List.nodup_range.filter _
  have he : n.primeFactors = l.toFinset := by
    ext p
    simp only [List.mem_toFinset, l, List.mem_filter, List.mem_range, decide_eq_true_eq,
      ← Nat.mem_primeFactors]
    exact ⟨fun hp => ⟨Nat.lt_succ_iff.mpr (Nat.le_of_mem_primeFactors hp), hp⟩, And.right⟩
  rw [radical, he, List.prod_toFinset _ hn, List.map_id]

/-- Primitive recursive by a bounded search characterizing `Nat.nthRoot`. -/
lemma primrec_nthRoot : Primrec₂ Nat.nthRoot := by
  have h : PrimrecRel fun (x : ℕ × ℕ) k => k ^ x.1 ≤ x.2 :=
    nat_le.comp (primrec_pow.comp snd (fst.comp fst)) (snd.comp fst)
  refine Primrec₂.mk ((Primrec.ite (Primrec.eq.comp fst (const 0))
    (const 1) (nat_findGreatest snd h)).of_eq ?_)
  rintro ⟨n, a⟩
  change (if n = 0 then 1 else Nat.findGreatest (fun k => k ^ n ≤ a) a) = Nat.nthRoot n a
  split
  · rename_i hn
    rw [hn, Nat.nthRoot_zero_left]
  · rename_i hn
    have hpow : Nat.nthRoot n a ^ n ≤ a := (Nat.le_nthRoot_iff hn).mp le_rfl
    exact Nat.findGreatest_eq_iff.mpr
      ⟨(Nat.le_pow (Nat.pos_of_ne_zero hn)).trans hpow, fun _ => hpow,
        fun _ hlt _ hk => hlt.not_ge ((Nat.le_nthRoot_iff hn).mpr hk)⟩

/-! ## Candidate list -/

theorem primrec_threshold : Primrec₂ threshold := by
  have hnum : Primrec fun x : ℕ × ℕ => 64000 * (x.2 + 2 * x.1) :=
    nat_mul.comp (const 64000) (nat_add.comp snd (nat_mul.comp (const 2) fst))
  have h : Primrec fun x : ℕ × ℕ => (64000 * (x.2 + 2 * x.1) + x.1 - 1) / x.1 :=
    nat_div.comp (nat_sub.comp (nat_add.comp hnum fst) (const 1)) fst
  have hs := primrec_pow.comp (const 2) h
  have hk := primrec_pow.comp (const 2) (primrec_pow.comp hs (const 50))
  have hh := primrec_pow.comp (const 2) (primrec_pow.comp hk (const 3))
  exact primrec_pow.comp (const 3) hh

lemma primrec_admissible : PrimrecPred Admissible := by
  refine (nat_lt.comp (const 0) fst).and ?_
  refine (nat_lt.comp (const 0) (fst.comp snd)).and ?_
  exact (Primrec.eq.comp (nat_add.comp fst (fst.comp snd)) (snd.comp snd)).and
    (primrec_coprime.comp fst (fst.comp snd))

lemma primrec_candidates : Primrec candidates := by
  have hcheck : PrimrecRel fun t n => Admissible t ∧ t.2.2 < n :=
    (primrec_admissible.comp fst).and (nat_lt.comp (snd.comp (snd.comp fst)) snd)
  have hmk : Primrec₂ fun x : ℕ × ℕ => fun b => (x.2, b, x.2 + b) :=
    (snd.comp fst).pair (snd.pair (nat_add.comp (snd.comp fst) snd))
  have hmap : Primrec₂ fun n a => (List.range n).map fun b => (a, b, a + b) :=
    list_map (list_range.comp fst) hmk
  exact hcheck.listFilter.comp (list_flatMap list_range hmap) Primrec.id

/-! ## Pairwise comparison and search -/

section

variable {α : Type} [Primcodable α]

lemma primrec_powerCode {p q : α → ℕ} {t : α → RawTriple}
    (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) :
    Primrec fun x => powerCode (p x) (q x) (t x) := by
  have hc := snd.comp (snd.comp ht)
  have hab := nat_mul.comp (fst.comp ht) (fst.comp (snd.comp ht))
  have hr := primrec_radical.comp (nat_mul.comp hab hc)
  exact (primrec_pow.comp hc hq).pair (primrec_pow.comp hr (nat_add.comp hp hq))

lemma primrec_compareLE {p q : α → ℕ} {t u : α → RawTriple}
    (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) (hu : Primrec u) :
    Primrec fun i => compareLE (p i) (q i) (t i) (u i) := by
  have hx := primrec_powerCode hp hq ht
  have hy := primrec_powerCode hp hq hu
  exact (nat_le.comp (nat_mul.comp (fst.comp hx) (snd.comp hy))
    (nat_mul.comp (fst.comp hy) (snd.comp hx))).decide

/-- Filter a list to elements satisfying an all-pairs condition. -/
private lemma primrec_filter_all {β : Type} [Primcodable β] {cs : α → List β}
    {test : α → β → β → Bool} (hc : Primrec cs)
    (ht : Primrec fun z : β × (β × α) => test z.2.2 z.1 z.2.1) :
    Primrec fun x => (cs x).filter (fun t => (cs x).all (fun u => test x u t)) := by
  have h₁ : PrimrecRel fun u (y : β × α) => test y.2 u y.1 = true :=
    Primrec.eq.comp ht (const true)
  have h₂ : PrimrecRel fun t x => (cs x).all (fun u => test x u t) = true :=
    (h₁.forall_mem_list.comp (hc.comp snd) Primrec.id).of_eq
      (fun _ => List.all_eq_true.symm)
  simpa only [id_eq, Bool.decide_eq_true] using h₂.listFilter.comp hc Primrec.id

end

/-- Computability of the list of all winners. -/
theorem primrec_winners : Primrec₂ winners := by
  refine primrec_filter_all (test := fun x : ℕ × ℕ => compareLE x.1 x.2)
    (primrec_candidates.comp (primrec_threshold.comp fst snd)) ?_
  exact primrec_compareLE (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)) fst (fst.comp snd)

/-! ## Optimal value and decoder -/

theorem primrec_maximumPower : Primrec₂ maximumPower := by
  have hh : Primrec fun l : List RawTriple => l.headD (1, 1, 2) := by
    simp only [List.headD_eq_head?_getD]
    exact option_getD.comp list_head? (const _)
  exact primrec_powerCode fst snd (hh.comp (primrec_winners.comp fst snd))

theorem primrec_dyadic :
    Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2) := by
  have hu : Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => (2 ^ x.2.2) ^ x.1) :=
    primrec_pow.comp (primrec_pow.comp (const 2) (snd.comp snd)) fst
  exact primrec_nthRoot.comp fst (nat_div.comp
    (nat_mul.comp (fst.comp (fst.comp snd)) hu) (snd.comp (fst.comp snd)))

end OAI.NumberTheory.ABC.Effective
end

end

section
-- merged from OAI.NumberTheory.ABC.Effective.EffectiveBound

/-!
# Effective abc from the logarithmic radical bound
-/

namespace OAI.NumberTheory.ABC.Effective

/-- The large-height inequality implies Theorem A, including the optimal multiplier. -/
public theorem effective_abc_of_log_radical_bound (hB : LogRadicalBound) : EffectiveBound where
  bound _ hδ a b c ha hb hadd hcop :=
    cutoff_mem_multipliers hB hδ a b c ⟨ha, hb, hadd, hcop⟩
  strict _ hδ _ _ _ ht := ratio_lt_seed_of_cutoff_le hB hδ ht
  optimal δ hδ :=
    ⟨finite_cut δ, optimum_pos δ, isLeast_optimum hB hδ, isGreatest_optimum δ⟩
  inputs := rat_pos_num_den
  threshold_eq _ _ := threshold_eq
  comparison p _ _ hq t u _ _ := compareLE_iff p hq t u
  enumeration _ _ hp hq := ⟨winners_ne_nil hp hq, fun _ => mem_winners_global hB hp hq⟩
  value _ _ := maximumPower_spec
  effective :=
    ⟨primrec_threshold, primrec_winners, primrec_maximumPower, primrec_dyadic⟩

end OAI.NumberTheory.ABC.Effective

end

section
-- merged from OAI.NumberTheory.ABC.Effective.OneTarget

namespace OAI.NumberTheory.ABC.Effective

/-- Simultaneous transport and the price obstruction rule out a single saving target. -/
public theorem one_target : Criterion :=
  Assembly.criterion_of_transport Fold.simultaneous_transport Price.obstruction

end OAI.NumberTheory.ABC.Effective

end

/-!
# Effective abc

Theorem A of OpenAI, *Effective abc and exceptional hypersurfaces for
higher sums*. Nonvanishing on the line and the one-target obstruction
give a strict radical bound at each sufficiently large height. This
provides a stopping point for the search for the best multiplier.
-/

namespace OAI.NumberTheory.ABC.Effective

/-- Above the height threshold, the logarithm of the radical exceeds
`(1 - η) * log c`. -/
public theorem log_radical_bound :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c)) :=
  Rational.log_radical_bound_of_nonvanishing Line.nonvanishing one_target

/-- Theorem A with its explicit inequality and optimal multiplier. For rational
exponent increments the optimum and all triples attaining it are computable. -/
public theorem effective_abc : EffectiveBound :=
  effective_abc_of_log_radical_bound log_radical_bound

/-- The explicit abc inequality for any positive real exponent increment. -/
public theorem explicit_abc_bound (δ : ℝ) (hδ : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) :=
  effective_abc.bound δ hδ a b c ha hb hadd hcop

/-- Every admissible triple at or beyond the cutoff has smaller ratio than `(1, 1, 2)`. -/
public theorem strict_cutoff (δ : ℝ) (hδ : 0 < δ) (t : RawTriple)
    (ht : Admissible t) (hc : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) :=
  effective_abc.strict δ hδ t.1 t.2.1 t.2.2 ht hc

/-- The least valid multiplier is attained by a triple below the cutoff. -/
public theorem optimal_multiplier (δ : ℝ) (hδ : 0 < δ) :
    (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ) :=
  effective_abc.optimal δ hδ

/-- For positive rational increments the cutoff and all maximizing triples are
uniformly primitive recursive. -/
public theorem primrec_maximizers :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ :=
  ⟨threshold, winners, effective_abc.effective.1, effective_abc.effective.2.1,
    fun p q hp hq => ⟨effective_abc.threshold_eq p q hp hq, effective_abc.enumeration p q hp hq⟩⟩

/-- For increment `p/q`, primitive recursive functions compute the rational
`q`-th power of the optimum and its dyadic approximations at every precision. -/
public theorem primrec_optimum :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ := by
  obtain ⟨_, _, hpower, hdyadic⟩ := effective_abc.effective
  refine ⟨maximumPower, fun x n => dyadic x.2 (maximumPower x.1 x.2) n,
    hpower, ?_, effective_abc.value⟩
  exact hdyadic.comp ((Primrec.snd.comp Primrec.fst).pair
    ((Primrec.comp hpower Primrec.fst).pair Primrec.snd))

end OAI.NumberTheory.ABC.Effective
