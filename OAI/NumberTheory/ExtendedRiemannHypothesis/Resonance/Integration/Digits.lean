module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitMap
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Saturation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Mirror
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowSpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.BandOps
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowBudget
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Charge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Extract

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Foundation

/-!
# Initial labels and scales of a pulse

Encoding of the labels as algebraic integers, initial view with variants
for pricing, and choice of scales satisfying numerical bounds.
-/

@[expose] public section
noncomputable section

open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-!
## Arithmetic of the initial labels

We run a pulse on three independent labels (subsequently the label
set will be extended many times). Two labels are vectors of independent
digits, the third is a permutation of lanes. We encode the digit
vectors by one vector of pairs (lead, full) of algebraic integers
using fixed representatives.

See "Input and assigned degree" in the pulse construction. In particular:

* Low and high pulses are built the same way. In the high case we won't
  use the second digit label or the second component.
* We don't store all coefficients of the paper's polynomial, just the
  leading signal and full value at `α`.
-/

/-- Initial label set (`Y`, permutation, `A`). -/
abbrev Labels (q n : ℕ) :=
  ((Fin n → ZMod q) × Equiv.Perm (Fin n)) × (Fin n → ZMod q)

namespace Initial

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {q n : ℕ}

/-- The controller label. -/
def ctrl (e : Labels q n) : Equiv.Perm (Fin n) :=
  e.1.2

/-- Paired input (lead, full), encoding `Y` and `A`. -/
def input : Sig n (Labels Q.q n) (𝓞 K × 𝓞 K) :=
  fun l e ↦ (Q.repOne (e.1.1 l), Q.repOne (e.2 l) + Q.α * Q.repOne (e.1.1 l))

/-- Log-width bound for the input, constant in asymptotics. -/
def height : ℝ :=
  2 * (Q.c + Q.C) + Real.log 2

lemma height_ge : Q.c + Q.C ≤ height Q := by
  unfold height
  linarith [Q.c_pos, Q.C_pos, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

lemma height_pos : 0 < height Q :=
  (add_pos Q.c_pos Q.C_pos).trans_le (height_ge Q)

variable (l : Fin n) (e : Labels Q.q n)

lemma width_fst : WidthLE (input Q l e).1 (height Q) :=
  (Q.width_repOne _).mono (height_ge Q)

lemma width_snd : WidthLE (input Q l e).2 (height Q) := by
  rw [height, two_mul]
  refine .add_same ((Q.width_repOne _).mono ?_) (Q.width_α.mul (Q.width_repOne _))
  exact le_add_of_nonneg_right (add_pos Q.c_pos Q.C_pos).le

lemma res_fst : Q.res (input Q l e).1 = e.1.1 l :=
  Q.res_repOne _

lemma res_snd : Q.res (input Q l e).2 = e.2 l := by
  simp [input]

lemma residual :
    (input Q l e).2 - Q.α * (input Q l e).1 = Q.repOne (Q.res (input Q l e).2) := by
  rw [res_snd]
  exact add_sub_cancel_right _ _

end Initial

namespace Initial

/-!
## The initial tensor before constructing a pulse

Independent labels as in the mirror bound, times one more independent
vector. When applying the birth cost estimates we'll keep track of the
price in three variants:

* the tensor itself;
* with copies of the added vector (`extra`);
* with the reveal from the mirror bound as well.

We also define the toll for such extra copies, a difference of widths.
-/

open Reflection.Mirror

variable {q : ℕ} (p : Params q) (n : ℕ)

/-- Initial state before extensions. -/
abbrev start [Fact q.Prime] : Birth.State where
  E := Labels q n
  view := (baseView q n p.Ssites p.Kinsites).prod (View.copies p.Kinsites id)

variable {n}

/-- Variant with extra copies of `A`. -/
def extra (D : Finset Plane) : View Plane (Labels q n) :=
  View.copies D Prod.snd

/-- Toll per lane for extra copies of `A`. -/
def toll (D : Finset Plane) : ℝ :=
  Real.log q * ((p.Kin ⊔ Cell.hull D).width - p.Kin.width)

/-- Revealing the mirror vector at (-1,1). -/
def reveal : View Plane (Labels q n) :=
  View.copy !₂[-1, 1] (permuted ∘ Prod.fst)

lemma extra_empty : extra (q := q) (n := n) ∅ = ⊥ := by
  ext
  simp [extra]

lemma toll_empty : toll p ∅ = 0 := by
  rw [toll, Cell.hull_empty, show (0 : Cell) = ⊥ from rfl, sup_bot_eq, sub_self, mul_zero]

variable (n)

lemma holds_ctrl [Fact q.Prime] : (start p n).center.HoldsOn p.S ctrl := by
  rw [Params.S, Cell.coe_hull]
  exact .convexHull (.insert_zero fun _ hx ↦ .actual fun _ _ h ↦ h.1.1.2 hx)

lemma held_input {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (p : Params Q.q) : Held (start p n).view p.Kin (input Q) := by
  intro i
  rw [Params.Kin, Cell.coe_hull]
  refine .convexHull (.insert_zero fun _ hx ↦ .actual ?_)
  intro e e' h
  have hy : e.1.1 = e'.1.1 := h.1.1.1 hx
  have ha : e.2 = e'.2 := h.1.2 hx
  simp only [input, hy, ha]

variable [Fact q.Prime]
open scoped Classical

lemma start_extra (D : Finset Plane) :
    ((start p n).view ⊔ extra D : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites).prod (View.copies (p.Kinsites ∪ D) id) := by
  ext
  simp only [extra, View.rel_sup, View.rel_prod, View.rel_copies, Finset.mem_union,
    or_imp, and_assoc, id_eq]

lemma start_extra_reveal (D : Finset Plane) :
    ((start p n).view ⊔ extra D ⊔ reveal : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted).prod
        (View.copies (p.Kinsites ∪ D) id) := by
  rw [start_extra]
  ext
  simp only [reveal, View.rel_sup, View.rel_prod, View.rel_copy, Function.comp_apply]
  exact and_right_comm

end Initial

/-!
## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions.
-/

open Primes

/-- Bound constant in low digits and raw seeds. -/
def exponent : ℕ := 200000

lemma exponent_pos : 0 < exponent := by decide

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}

/-- Parameters tuned to a digit. -/
structure Tuned (p : Params Q.q) (d : Digit s) : Prop where
  prime_large : 10 ^ 6 ≤ Q.q
  B : p.B = d.R
  k : p.k = if d.low then s.m else Q.q
  input : Initial.height Q ≤ Real.log p.B
  input_le : Initial.height Q ≤ s.b
  prime_le : (Q.q : ℝ) ≤ Real.log p.B
  secant : 1000 * (Q.q : ℝ) ^ 2 ≤ p.B

/-- Eventually every digit admits tuned parameters with `B` arbitrarily large. -/
lemma exists_tuned (sa : ScaleParams) (hq : 10 ^ 6 ≤ Q.q) (x : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s, ∃ p : Params Q.q, Tuned Q p d ∧ x ≤ p.B := by
  filter_upwards [Digit.eventually_R_ge (1000 * (Q.q : ℝ) ^ 2),
    Digit.eventually_R_ge (Real.exp Q.q),
    Digit.eventually_R_ge (Real.exp (Initial.height Q)), Digit.eventually_R_ge x,
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Initial.height Q))]
    with s h₁ h₂ h₃ h₄ h₅ d
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [h₁ d]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R, q_ge := Q.q_one_lt, q_bound := hR
      k_ge := by split <;> first | exact s.m_ge | exact Q.q_one_lt
      k_pow := by split <;> first | exact ⟨_, s.m_pow⟩ | exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split_ifs with h
        · exact (d.R_low h).symm ▸ le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      B_ge := by linarith }
  exact ⟨p, { prime_large := hq, B := rfl, k := rfl, input_le := h₅, secant := h₁ d
              input := (Real.le_log_iff_exp_le p.B_pos).mpr (h₃ d)
              prime_le := (Real.le_log_iff_exp_le p.B_pos).mpr (h₂ d) }, h₄ d⟩

variable {Q} {p : Params Q.q} {d : Digit s}

namespace Tuned

lemma k_low (h : Tuned Q p d) (hl : d.low) : p.k = s.m :=
  h.k.trans (ite_eq_left hl)

lemma k_high (h : Tuned Q p d) (hl : ¬ d.low) : p.k = Q.q :=
  h.k.trans (ite_eq_right hl)

lemma B_low (h : Tuned Q p d) (hl : d.low) : p.B = (s.m : ℝ) ^ 100 :=
  h.B.trans (d.R_low hl)

lemma τ (h : Tuned Q p d) : p.B⁻¹ ≤ d.τ := by
  rw [h.B, ← d.τ_sq]
  exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)

lemma accuracy (h : Tuned Q p d) : p.B⁻¹ ≤ exponent / d.R := by
  rw [h.B, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast exponent_pos) d.R_pos.le

lemma raw_size (h : Tuned Q p d) :
    p.B ^ 2000 ≤ (s.m : ℝ) ^ exponent := by
  rw [h.B, show exponent = 100 * 2000 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.R_pos.le d.R_upper _

private lemma raw_width_aux (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ 5 := by
  rw [h.k_high hl]
  calc
    _ ≤ Real.log p.B * Real.log p.B ^ 4 :=
      mul_le_mul_of_nonneg_right h.prime_le (by positivity)
    _ = _ := by rw [← pow_succ', h.B]

lemma raw_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ exponent :=
  (h.raw_width_aux hl).trans (pow_le_pow_right₀ d.one_le_log_R (by decide))

lemma raw_bank_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log s.m ^ exponent := by
  have hlower : 10 ^ 6 ≤ Real.log d.R :=
    le_trans (by exact_mod_cast h.prime_large) (h.B ▸ h.prime_le)
  have hupper : Real.log d.R ≤ 100 * Real.log s.m := by
    convert Real.log_le_log d.R_pos d.R_upper using 1
    rw [Real.log_pow]
    norm_num
  have hm : 100 ≤ Real.log s.m := by linarith
  calc
    _ ≤ Real.log d.R ^ 5 := h.raw_width_aux hl
    _ ≤ (Real.log s.m ^ 2) ^ 5 := by
      refine pow_le_pow_left₀ (by linarith) (hupper.trans ?_) _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hm (by linarith)
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)

/-- Clearing the leading multiplier by dividing `β` by `k` copies of `α`:
the excess width linear in `k` fits the low-digit allowance. -/
lemma low_width (h : Tuned Q p d) (hl : d.low) {x : 𝓞 K}
    (hx : WidthLE x (p.k * Real.log p.B ^ 4)) :
    WidthLE (Q.quotPow d.j 1 p.k * x)
      (d.j * Q.c + s.m * Real.log d.R ^ exponent) := by
  refine ((Q.width_quotPow _ _ _).mul hx).mono ?_
  rw [← h.k_low hl, Nat.cast_one, one_mul]
  rw [add_assoc]
  refine add_le_add (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)) ?_
  -- (k+1)C + k ℓ⁴ ≤ k ℓ^exponent
  have hC := (Initial.height_ge Q).trans h.input
  have hC' : Q.C ≤ Real.log p.B := by linarith [Q.c_pos]
  have hl3 : 3 ≤ Real.log p.B :=
    le_trans (by exact_mod_cast (show 3 ≤ Q.q from le_trans (by decide) h.prime_large)) h.prime_le
  have hl1 : 1 ≤ Real.log p.B := by linarith
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  calc
    _ ≤ (2 * p.k) * Real.log p.B ^ 4 + p.k * Real.log p.B ^ 4 := by
      have := Q.C_pos
      gcongr
      · linarith
      · exact hC'.trans (le_self_pow₀ hl1 (by decide))
    _ = p.k * (Real.log p.B ^ 4 * 3) := by ring
    _ ≤ p.k * (Real.log p.B ^ 4 * Real.log p.B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ, ← h.B]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (Nat.cast_nonneg _)

end Tuned

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Realization

/-!
# Realizing a pulse on the initial tensor

Bundle exactly the result of applying the integer pulse construction.
For pricing, pass to the pulse on the leading residues. We'll always
treat prices allowing copies of the second vector label `A` at an
arbitrary finite set `D`. High digits will take `D` empty; low digits
will take a singleton on the positive horizontal axis.

Verify that, with the mirror bound and the pulse saturation theorem,
we obtain both the birth (including the toll for those copies) and the
saturation estimates, for all sufficiently large lane counts.
-/

@[expose] public section
noncomputable section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes Birth Filter

variable {K : Type} [Field K]

/-! ## Realization -/

section

variable [NumberField K] (Q : DigitPrime K)

/-- A realization of the paired pulse extending the initial tensor. -/
structure Realization (p : Params Q.q) (n : ℕ) where
  T : State
  f : Hom (Initial.start p n) T
  born : Born f (n / p.B ^ 120)
  setup : Setup p T.view n (𝓞 K × 𝓞 K)
  ctrl : setup.ctrl = Initial.ctrl ∘ f
  input : setup.Y = fun l ↦ Initial.input Q l ∘ f
  fork : Fork p n T.E (𝓞 K × 𝓞 K)
  final : fork.Final setup
  narrow : Narrow (fork.raw setup.ctrl p.k) (p.k * Real.log p.B ^ 4)
  narrow_fst : BranchNarrow fork.fst (p.k * Real.log p.B ^ 4)
  narrow_snd : BranchNarrow fork.snd (p.k * Real.log p.B ^ 4)

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

/-- Paired integer output. -/
def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k

lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩

/-- Leading integer output, our digit observable. -/
def o : Sig n r.T.E (𝓞 K) :=
  lead r.out

/-- View with copies of the second vector label. -/
def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Initial.extra D).comap r.f

lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Initial.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]

variable (D : Finset Plane)

lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl

/-- Setup in the residue field, leading component. -/
def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)

lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp

/-- The mirror reveal of this reduced pulse is already defined over the
initial labels; consequently its price increment can be bounded from
below using the birth comparison. -/
lemma copy_b :
    View.copy !₂[-1, 1] (Function.swap (r.reduced D).b) = Initial.reveal.comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl

variable {sa : ScaleParams} {s : Scale Q.q sa}

/-- The two price estimates needed: birth charge and standalone
saturation, the latter for every profile. -/
structure Priced (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (d : Digit s) : Prop where
  birth (D : Finset Plane) :
    H.center r.T.view + n * Initial.toll p D ≤
      J.center (r.star D) + n * (exponent / d.R)
  saturation (D : Finset Plane) {F : Profile} :
    ApertureProfile F → Saturation Q J exponent d F (r.star D) r.o

end Realization

/-- Eventually every digit admits a pulse realization for tuned
parameters, even for every lane count (price estimates not yet requested). -/
theorem realize (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [exists_tuned Q sa hq b] with s hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩

end

/-!
## Price estimates after realizing a pulse

See "Price of the low residues" and "The mirror estimate after splitting".
We leverage the small total birth error twice:

* the move from H to J and copying the A-vector costs (at least)
  its toll up to the birth error;
* the mirror reveal, over J and even after those copies, has high
  cost by the mirror bound, again allowing for birth error.
-/

open Reflection.Mirror

namespace Initial

/-! ### Before extensions, the prices are simple -/

variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ)
variable (J : ColdPrice (ZMod q))

open scoped Classical

private lemma copies {F : Type} [Field F] (P : ColdPrice F)
    {X : Type} [Finite X] (s : Finset Plane) :
    P.center (View.copies s (id : X → X)) = (Cell.hull s).width * Real.log (Nat.card X) := by
  rw [Price.center_copies, Cell.width_hull]

private lemma base_eq (H : ColdPrice K) :
    H.center (baseView q n p.Ssites p.Kinsites) = J.center (baseView q n p.Ssites p.Kinsites) := by
  change H.center ((View.copies _ id).prod (View.copies _ id)) =
    J.center ((View.copies _ id).prod (View.copies _ id))
  rw [Price.center_prod, Price.center_prod, copies, copies, copies, copies]

/-- Changing price and copying `A` on an extra set `D` increases
the price by exactly the corresponding toll. -/
private lemma cost_extra (H : ColdPrice K) (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D) = H.center (start p n).view + n * toll p D := by
  have hx : Cell.hull (p.Kinsites ∪ D) = p.Kin ⊔ Cell.hull D := by
    simp [Params.Kin, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [start_extra]
  unfold start
  rw [Price.center_prod, Price.center_prod, copies, copies, hn, hx, base_eq p n J H]
  unfold toll Params.Kin
  ring

/-- Increment for revealing the permuted vector in the initial
tensor with extra copies. -/
private lemma cost_reveal (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D ⊔ reveal) - J.center ((start p n).view ⊔ extra D) =
    J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView q n p.Ssites p.Kinsites) := by
  rw [start_extra_reveal, start_extra, Price.center_prod, Price.center_prod,
    add_sub_add_right_eq_sub]

end Initial

namespace Realization

open Initial

variable [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable (r : Realization Q p n)
variable (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
variable (D : Finset Plane)

/-! ### Transfer through all extensions -/

private lemma birth :
    H.center r.T.view + n * Initial.toll p D ≤ J.center (r.star D) + n / p.B ^ 120 := by
  obtain ⟨_, hb⟩ := r.born.nominal
  have h := (hb.interval_more (extra D) J).1
  rw [cost_extra p n J H] at h
  unfold star
  linarith only [h, (hb.interval H).2]

private lemma reveal_lb :
    J.center (baseView Q.q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView Q.q n p.Ssites p.Kinsites) - n / p.B ^ 120 ≤
    J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) -
      J.center (r.star D) := by
  rw [← cost_reveal p n J D, r.copy_b]
  obtain ⟨b, hb⟩ := r.born.nominal
  have h₁ : b ≤ J.center (r.star D ⊔ reveal.comap r.f) -
      J.center ((start p n).view ⊔ extra D ⊔ reveal) := by
    rw [star, sup_assoc, sup_assoc]
    exact (hb.interval_more (extra D ⊔ reveal) J).1
  have h₂ : J.center (r.star D) - J.center ((start p n).view ⊔ extra D) ≤ b + n / p.B ^ 120 :=
    (hb.interval_more (extra D) J).2
  linarith only [h₁, h₂]

private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring

variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}

/-- Every realization succeeds in the price estimates, on sufficiently
many lanes. -/
theorem priced (hm : MirrorBound) (hs : PulseSaturation)
    (h : Tuned Q p d) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n, r.Priced H J d := by
  filter_upwards [hm J.toPrice p.mirrorData] with n hn r
  constructor
  · intro D
    apply (r.birth H J D).trans
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
    have h₂ : (p.B ^ 120)⁻¹ ≤ p.B⁻¹ :=
      inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))
    gcongr
    exact h₂.trans h.accuracy
  · intro D F hf
    have hb : (r.reduced D).MirrorBudget J :=
      (mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (r.reveal_lb J D))
    have hsat := hs h.secant h.τ d.τ_le_one (r.reduced_pulse D) hb hf
    unfold Saturation
    exact le_trans (by gcongr; exact h.accuracy) hsat

end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

end

/-!
# Completing the digits

Combine the pulse price estimates with low propagation or extraction
of seed geometry. We get the low and high halves, the latter before
further splitting.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

variable {K : Type} [Field K] [NumberField K]

/-!
## Low signals and low digits

In a low digit circuit, before or after extensions, we take one low
signal per lane: the full input value. Its residue is exactly `A`.
We check the size conditions and that the total charge is the toll
for copying the label vector `A`. With the low propagation theorem
and the required price estimates, we get a full circuit.
-/

section

variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}

namespace Initial

/-- One low signal per lane. -/
def lows (l : Fin n) : Low Q (Labels Q.q n) where
  x := full (input Q) l
  h := height Q
  cell := p.Kin
  S := s.L.div (by exact_mod_cast p.k_pos : (0 : ℝ) < p.k)
  s := 1 / s.b / p.k
  v := 10 * p.k
  h_nonneg := (height_pos Q).le
  width := width_snd Q l
  fundamental := s.regL.fundamental.div _
  s_pos := by have := s.b_pos; have := p.k_pos; positivity
  s_le := by
    intro f hf
    rw [Band.mem_carrier_div] at hf
    exact (div_le_iff₀' (by exact_mod_cast p.k_pos)).mpr (s.regL.subset hf).1
  v_pos := by have := p.k_pos; positivity

lemma lows_res (l : Fin n) (e : Labels Q.q n) :
    (lows Q p s l).res e = e.2 l :=
  res_snd Q l e

/-- Destination of copies in the low case. -/
def destinations {q : ℕ} (p : Params q) : Finset Plane :=
  {(10 * p.k : ℝ) • axis}

lemma lows_view {E : Type} (V : View Plane E) (f : E → Labels Q.q n) :
    V.withLows (fun l ↦ (lows Q p s l).comap f) = V ⊔ (extra (destinations p)).comap f := by
  ext r e e'
  simp only [View.rel_withLows, Low.dest_comap, Low.res_comap, Function.comp_apply, lows_res,
    View.rel_sup, View.rel_comap, extra, destinations, View.rel_copies, Finset.mem_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun h hr ↦ funext fun l ↦ h l hr, fun h l hr ↦ congrFun (h hr) l⟩

variable {Q p s} {d : Digit s}

/-- Budget term after bounding the angular integral over the whole circle. -/
private lemma budget_bound (h : Tuned Q p d) (hl : d.low) (l : Fin n) :
    (lows Q p s l).budget ≤ s.m * (s.b : ℝ) ^ 10 := by
  have hb : (2 : ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have h₁ : 1 + height Q ≤ (s.b : ℝ) ^ 2 := by nlinarith [h.input_le]
  refine (lows Q p s l).budget_le.trans ?_
  change (1 + height Q) / (1 / s.b / p.k) * 2 ≤ _
  rw [h.k_low hl, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ (s.b : ℝ) ^ 2 * s.m * s.b * s.b := by gcongr
    _ = s.m * (s.b : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> linarith

variable (n)

lemma lowsOK (h : Tuned Q p d) (hl : d.low) :
    LowOK (start p n).view n (lows Q p s)
      (s.m * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ exponent) := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have bound (i : ℕ) (hi : i ≤ exponent) : (s.m : ℝ) ^ i ≤ (s.m : ℝ) ^ exponent :=
    pow_le_pow_right₀ (by linarith) hi
  constructor
  · exact fun l ↦ (held_input n Q p l).map Prod.snd
  · simpa [nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ budget_bound h hl l
  · rw [Fintype.card_fin]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  · intro _
    change 10 * (p.k : ℝ) ≤ _
    rw [h.k_low hl]
    refine le_trans ?_ (bound 5 (by decide))
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm _)
  · intro _
    change (1 / s.b / (p.k : ℝ))⁻¹ ≤ _
    rw [h.k_low hl, div_div, one_div, inv_inv]
    refine le_trans ?_ (bound 2 (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.b_le_m) (Nat.cast_nonneg _)
  · intro l
    refine le_trans ?_ (bound 100 (by decide))
    simp only [lows, Band.card_div]
    exact_mod_cast s.regL.card_le

end Initial

namespace Realization

open NumberField

variable {Q p} (r : Realization Q p n)

/-- Low signals in the extended state. -/
def lows (l : Fin n) : Low Q r.T.E :=
  (Initial.lows Q p s l).comap r.f

lemma lows_view :
    r.T.view.withLows (r.lows s) = r.star (Initial.destinations p) :=
  Initial.lows_view Q p s r.T.view r.f

lemma lows_charge :
    charge (r.lows s) = n * Initial.toll p (Initial.destinations p) := by
  have per (l : Fin n) : (r.lows s l).charge = Initial.toll p (Initial.destinations p) :=
    (r.lows s l).charge_eq
  simp only [charge, per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma lows_copy (l : Fin n) :
    (r.lows s l).x = full r.setup.Y l := by
  rw [r.input]
  rfl

lemma lows_residual (l : Fin n) (e : r.T.E) :
    Q.repOne ((r.lows s l).res e) = full r.setup.Y l e - Q.α * lead r.setup.Y l e := by
  rw [r.input]
  exact (Initial.residual Q l _).symm

variable {s}

/-- Low activation output signal built from full values. -/
def z (d : Digit s) : Sig n r.T.E (𝓞 K) :=
  fun l e ↦ Q.quotPow d.j 1 p.k * full r.out l e

variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {d : Digit s} {F : Profile}

/-- A successful realization gives a full circuit at a low digit. -/
theorem fullDigit (lowProp : LowPropagation) (h : Tuned Q p d)
    (hl : d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    FullDigit Q H J exponent d F r.T.view (r.lows s) r.o (r.z d) where
  low := by
    refine (Initial.lowsOK n h hl).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    rw [ite_eq_left hl]
    exact h.low_width hl (r.narrow l e).2
  tag t ht l P _ hs := by
    refine lowProp.tag r.pulse (h.k_low hl) (h.B_low hl).ge (r.lows_copy s)
      (fun _ ↦ rfl) ?_ t ht _ l (Momentum.of P) ?_
    · intro _ f hf'
      exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hf')
    · simp [hs]
  birth := by rw [r.lows_charge, r.lows_view]; exact hp.birth _
  peel l := by
    have hq : Q.quotPow d.j 1 p.k * Q.α ^ p.k = Q.β d.j :=
      Q.quotPow_mul (by rw [one_mul, h.k_low hl]; exact d.ge)
    exact (lowProp.peel r.pulse (lows := r.lows s)
      (fun _ ↦ rfl) (fun i ↦ ⟨_, r.lows_residual s i⟩) hq s.N l).weaken hf.le
  standalone := by rw [r.lows_view]; exact hp.saturation _ hf

end Realization

end

/-! ## High seeds -/

namespace Realization

variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/-- A successful realization gives a raw seed at a high digit. -/
theorem rawSeed (r : Realization Q p n) (h : Tuned Q p d)
    (hl : ¬ d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    IsRawSeed Q H J exponent d F r.T.view r.o where
  birth := by
    simpa only [star_empty, Initial.toll_empty, mul_zero, add_zero] using hp.birth ∅
  standalone := by simpa only [star_empty] using hp.saturation ∅ hf
  height l e := (r.narrow l e).1.mono (h.raw_width hl)
  bank :=
    r.final.seed r.narrow_fst r.narrow_snd (h.raw_bank_width hl) (h.k_high hl) h.raw_size

end Realization

/-! ## Result -/

open Reflection.Mirror

/-- Both halves (high seeds before further splitting). -/
theorem digits (hm : MirrorBound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    CanLowDigit Q sa H J ∧ CanRawSeed Q sa H J := by
  constructor
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d F hl hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf (hn r)⟩
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d hl F hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, _, _, r.rawSeed h hl hf (hn r)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
