module

public import OAI.NumberTheory.Beal.Width.Shape
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.Width.Laws
public import OAI.NumberTheory.ABC.LogRootDiscriminant
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Rate
public import OAI.NumberTheory.Beal.Segre.Coefficients
public import OAI.NumberTheory.Beal.WindowPrice.Test

section
-- merged from OAI.NumberTheory.Beal.Width.Low

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real
open IsDedekindDomain

/-- Prime ideal factorization of the expansion step. -/
structure Low (K : Type) [Field K] [NumberField K] (D : ℕ) where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace K
  inj : Function.Injective v
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  factor : Ideal.span {(D : 𝓞 K)} = ∏ i, (v i).asIdeal ^ m i

attribute [instance] Low.fin

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

theorem low_exists (hD : 1 < D) : Nonempty (Low K D) := by
  classical
  let I := Ideal.span {(D : 𝓞 K)}
  have hI : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (by omega : D ≠ 0))
  let m (v : FinPlace K) := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  let s := Set.Finite.toFinset (Ideal.hasFiniteMulSupport hI)
  refine ⟨⟨hD, s, Subtype.val, Subtype.val_injective, fun i => m i, ?_, ?_⟩⟩
  · intro i
    have h : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ |>.mp i.property
    exact Nat.pos_of_ne_zero fun he => h (by rw [he, pow_zero])
  · have h := Ideal.finprod_heightOneSpectrum_factorization hI
    rw [finprod_def, dite_eq_left (Ideal.hasFiniteMulSupport hI), ← Finset.prod_attach] at h
    exact h.symm

namespace Low
variable (L : Low K D)

abbrev prime (i : L.ι) : Ideal (𝓞 K) := (L.v i).asIdeal
abbrev k (i : L.ι) : Type := Res (L.v i)
abbrev red (i : L.ι) : 𝓞 K →+* L.k i := Res.red (L.v i)

theorem prime_inj : Function.Injective L.prime :=
  fun _ _ h => L.inj (HeightOneSpectrum.ext h)

theorem dvd_iff (x : 𝓞 K) : (D : 𝓞 K) ∣ x ↔ ∀ i, x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [prime]
  · exact fun _ _ _ _ h => (HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow

theorem mem (i : L.ι) : (D : 𝓞 K) ∈ L.prime i ^ L.m i :=
  (L.dvd_iff _).mp dvd_rfl i

theorem prod_card :
    ∏ i, Fintype.card (L.k i) ^ L.m i = D ^ finrank ℚ K := by
  have h := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at h
  simpa only [k, Res.card, map_pow] using h.symm

theorem crt (n : L.ι → ℕ) (x : L.ι → 𝓞 K) :
    ∃ y, ∀ i, y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ := exists_forall_sub_mem_ideal (s := Finset.univ) L.prime n
    (fun i _ => (L.v i).prime) (fun _ _ _ _ => L.prime_inj.ne) (fun i => x i)
  exact ⟨y, fun _ => h _ (Finset.mem_univ _)⟩

theorem exists_uniformizer : ∃ x, ∀ i, (L.v i).intValuation x = WithZero.exp (-1) := by
  choose x hx using fun i => (L.v i).intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := L.crt (fun _ => 2) x
  refine ⟨y, fun i => ?_⟩
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  rw [hx i]
  exact (((L.v i).intValuation_le_pow_iff_mem _ 2).mpr (hy i)).trans_lt
    (WithZero.exp_lt_exp.mpr (by decide))

/-- Wrap multiplier. -/
def δ : 𝓞 K := L.exists_uniformizer.choose

theorem val_delta_pow (i : L.ι) (b : ℕ) :
    (L.v i).intValuation (L.δ ^ b) = WithZero.exp (-(b : ℤ)) := by
  rw [δ, map_pow, L.exists_uniformizer.choose_spec]
  simp

theorem delta_pow_mem (i : L.ι) (b : ℕ) : L.δ ^ b ∈ L.prime i ^ b :=
  ((L.v i).intValuation_le_pow_iff_mem ..).mp (L.val_delta_pow i b).le

theorem dvd_delta_pow : ∃ b : ℕ, (D : 𝓞 K) ∣ L.δ ^ b := by
  obtain ⟨b, h⟩ := Finite.exists_le L.m
  exact ⟨b, (L.dvd_iff _).mpr fun i => Ideal.pow_le_pow_right (h i) (L.delta_pow_mem i b)⟩

/-! ### Reading leading terms -/

/-- Precision for reading through place-value digit `b`. -/
def Prefix (i : L.ι) (b : ℕ) := 𝓞 K ⧸ (L.prime i ^ (b + 1))
deriving CommRing

instance (i : L.ι) (b : ℕ) : Finite (L.Prefix i b) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ (L.v i).ne_bot)

def clip (i : L.ι) (b : ℕ) : 𝓞 K →+* L.Prefix i b := Ideal.Quotient.mk _

theorem clip_zero {i : L.ι} {b : ℕ} {x : 𝓞 K} :
    L.clip i b x = 0 ↔ x ∈ L.prime i ^ (b + 1) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem prefix_char {i : L.ι} {b : ℕ} (hb : b < 2 * L.m i) :
    ((D ^ 2 : ℕ) : L.Prefix i b) = 0 := by
  rw [← map_natCast (L.clip i b), clip_zero, Nat.cast_pow]
  apply Ideal.pow_le_pow_right hb
  rw [two_mul, pow_add, pow_two]
  exact Ideal.mul_mem_mul (L.mem i) (L.mem i)

theorem clip_shift_zero (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  rw [clip_zero, prime, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
    val_delta_pow, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_le_mul_iff_right₀ WithZero.exp_pos, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, red, Res.red_eq_zero]

/-- Insert into last digit: here digit operations are additive. -/
def insertLast (i : L.ι) (b : ℕ) : L.k i →+ L.Prefix i b :=
  (L.red i).toAddMonoidHom.liftOfSurjective (Res.red_surjective _)
    ⟨(L.clip i b).toAddMonoidHom.comp (AddMonoidHom.mulLeft (L.δ ^ b)),
      fun _ => (L.clip_shift_zero i b _).mpr⟩

theorem insertLast_red (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.insertLast i b (L.red i x) = L.clip i b (L.δ ^ b * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertLast_inj (i : L.ι) (b : ℕ) : Function.Injective (L.insertLast i b) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := (Res.red_surjective (L.v i) : Function.Surjective (L.red i)) y
  rw [insertLast_red]
  exact (L.clip_shift_zero ..).mp

/-! ### Low signal -/

def rep (i : L.ι) (y : L.k i) : 𝓞 K := (Res.red_surjective _ y).choose
theorem red_rep (i : L.ι) (y : L.k i) : L.red i (L.rep i y) = y :=
  (Res.red_surjective _ y).choose_spec

def table (z : ∀ i, Fin (L.m i) → L.k i) : 𝓞 K :=
  (L.crt L.m (fun i => ∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i k))).choose

/-- Length of low input for one prime residue. -/
abbrev len (q : ℕ) (i : L.ι) : ℕ := L.m i * q

/-- Low digits. -/
abbrev Digits (q : ℕ) := ∀ i, Fin (L.len q i) → L.k i

variable {q : ℕ}

def signal (z : L.Digits q) (j : Fin q) : 𝓞 K :=
  L.table (fun i k => z i (finProdFinEquiv (k, j)))

theorem signal_lead (z : L.Digits q) (j : Fin q) (i : L.ι) :
    L.signal z j -
        (∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i (finProdFinEquiv (k, j)))) ∈
      L.prime i ^ L.m i :=
  (L.crt _ _).choose_spec i

theorem bound_signal : ∃ B : ℝ, 0 ≤ B ∧ ∀ {q} (z : L.Digits q), Small B (L.signal z) := by
  obtain ⟨B, h⟩ := Finite.exists_le
    (fun (p : (K →+* ℂ) × (∀ i, Fin (L.m i) → L.k i)) => ‖embO p.1 (L.table p.2)‖)
  exact ⟨max 0 B, le_max_left .., fun z j σ => le_max_of_le_right (h (σ, _))⟩

theorem card_digits : Nat.card (L.Digits q) = (D ^ finrank ℚ K) ^ q := by
  classical
  rw [Digits, Nat.card_eq_fintype_card, Fintype.card_pi, ← L.prod_card, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.card_fun, Fintype.card_fin, len, pow_mul]

theorem log_sum :
    ∑ i, L.m i * log (Nat.card (L.k i)) = finrank ℚ K * log D := by
  have h := congrArg (fun n : ℕ => log (n : ℝ)) L.prod_card
  simp only [Nat.cast_prod, Nat.cast_pow] at h
  rw [Real.log_prod (by intros; positivity)] at h
  simpa only [Nat.card_eq_fintype_card, log_pow] using h

end Low

end OAI.NumberTheory.Beal.Width
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Width.Setup

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter Matrix
open scoped BigOperators

@[expose] public section

structure Setup (K : Type) [Field K] [NumberField K] (D : ℕ) where
  angle : Angle
  q : ℕ
  pos : 0 < q
  aux : FinPlace K
  L : Low K D
  S : Shape aux D q

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
local notation "eK" => finrank ℚ K

namespace Setup
variable (P : Setup K D)

instance : NeZero P.q := ⟨P.pos.ne'⟩

def stage : Stage K P.q := ⟨P.L.δ, P.S.M⟩

def packet {A : Type} (l : A → Leaf K P.q) : Packet K P.q A :=
  ⟨P.angle, P.stage, l⟩

def mix (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) (j : Fin P.q) : 𝓞 K :=
  D * x j + P.L.signal z j

open scoped Classical in
def expand (l : Leaf K P.q) : Leaf K P.q :=
  ⟨l.α × P.L.Digits P.q, fun x => P.mix (l.sig x.1) x.2⟩

def leaf (n : ℕ) : Leaf K P.q :=
  Nat.rec P.S.leaf (fun _ => P.expand) n

def family : Family K := ⟨P.q, P.angle, P.stage, P.leaf⟩

theorem leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem leaf_succ (n) : P.leaf (n+1) = P.expand (P.leaf n) := rfl

include P in
theorem D_two : (2 : ℝ) ≤ D := by exact_mod_cast P.L.gt
include P in
theorem D_pos : (0 : ℝ) < D := two_pos.trans_le P.D_two

theorem width_expand (l) : (P.expand l).width = l.width + log D := by
  have hc : Fintype.card (P.expand l).α = Fintype.card l.α * (D ^ eK) ^ P.q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, P.L.card_digits, Nat.card_eq_fintype_card]
  have hD := P.D_pos
  have he : 0 < eK := Module.finrank_pos
  rw [Leaf.width, Leaf.width, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr P.pos.ne')
      (Nat.cast_ne_zero.mpr he.ne'))]

theorem width (n) : (P.leaf n).width = start P.aux + n * log D := by
  induction n with
  | zero => rw [leaf_zero, Shape.width _ P.pos, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [leaf_succ, width_expand, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

/-- Static constraints. No price statements. -/
structure Static (g : Rate) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le (i : P.L.ι) : P.L.m i ≤ g.n 1
  step_log : eK * log D ≤ g.r 1
  launch_log : log (Nat.card (Res P.aux)) ≤ g.r 1
  width_zero : (P.leaf 0).width ≤ g.r 10
  shaped (n : ℕ) : (P.leaf n).Shaped ε
  tame (n : ℕ) : P.stage.Tame (P.leaf n) (g.r 10)

end Setup

end

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

/-! ### Preserving margins -/

section
variable {B : ℝ} (hB : 0 ≤ B) (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
include hB hlo

private theorem margin_mix (x z j σ) :
    ‖embO σ (P.mix x z j)‖ + B ≤ D * (‖embO σ (x j)‖ + B) := by
  rw [mix, map_add, map_mul, map_natCast]
  refine (add_le_add_left (norm_add_le ..) _).trans ?_
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    ((add_le_add_left (hlo z j σ) _).trans (by rw [← two_mul]; gcongr; exact P.D_two)) _

private theorem power_mix (x z) :
    power B (P.mix x z) ≤ (D : ℝ) ^ 2 * power B x := by
  simp only [power, Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ => Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add, mul_one, ← mul_pow]
  exact add_le_add (one_le_pow₀ (one_le_two.trans P.D_two))
    (pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo x z j σ) _)

open scoped Classical in
private theorem power_expand (l : Leaf K P.q) :
    𝔼 y, power B ((P.expand l).sig y) ≤ (D : ℝ) ^ 2 * 𝔼 x, power B (l.sig x) := by
  change 𝔼 y : l.α × P.L.Digits P.q, power B (P.mix (l.sig y.1) y.2) ≤ _
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ =>
    Finset.expect_le Finset.univ_nonempty (fun z _ => P.power_mix hB hlo (l.sig x) z)

variable {C ε : ℝ} (hs : P.S.Bounds B ε C)
include hs

private theorem power_le (n) :
    𝔼 x, power B ((P.leaf n).sig x) ≤ exp ((P.leaf n).width + sphereTerm K + ε) ^ 2 := by
  induction n with
  | zero =>
    rw [leaf_zero, P.S.width P.pos]
    exact hs.power_le
  | succ n ih =>
    rw [leaf_succ, width_expand]
    refine (P.power_expand hB hlo _).trans <|
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_
    rw [add_comm _ (log D), add_assoc (log D), add_assoc (log D), exp_add (log D),
      exp_log P.D_pos, mul_pow]

private theorem shaped (n) : (P.leaf n).Shaped ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, log_le_iff_le_exp (by positivity),
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  refine le_trans ?_ (P.power_le hB hlo hs n)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ : K →+* ℂ, (1 + ‖embO σ ((P.leaf n).sig x i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      refine Eq.trans ?_ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB

private theorem signal_le {R : ℝ} (hR : 0 ≤ R) (hR' : C + B ≤ R) (n x) :
    Small (R * exp (P.leaf n).width) ((P.leaf n).sig x) := by
  intro j σ
  refine (le_add_of_nonneg_right hB).trans ?_
  induction n with
  | zero =>
    have e : 1 ≤ exp (start P.aux) := one_le_exp_iff.mpr (by
      unfold start
      exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity))
    refine (add_le_add_left (hs.signal x j σ) _).trans (hR'.trans ?_)
    rw [leaf_zero, P.S.width P.pos]
    exact le_mul_of_one_le_right hR e
  | succ n ih =>
    refine (P.margin_mix hB hlo ((P.leaf n).sig x.1) x.2 j σ).trans <|
      (mul_le_mul_of_nonneg_left (ih x.1) P.D_pos.le).trans_eq ?_
    rw [leaf_succ, width_expand, exp_add, exp_log P.D_pos, mul_comm (D : ℝ), mul_assoc]

end

/-! ### Gate size -/

section
variable {R : ℝ} (hR : 1 ≤ R) (hq : (P.q : ℝ) ≤ R)
include hR hq

omit hR in
private theorem sum_le {f : Fin P.q → 𝓞 K} {σ : K →+* ℂ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, ‖embO σ (f i)‖ ≤ u) :
    ‖embO σ (∑ i, f i)‖ ≤ R * u := by
  rw [map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hq hu

private theorem gate_le (hM : ∀ i, Small R (P.S.M i)) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R)
    {x y : Fin P.q → 𝓞 K} {u : ℝ} (hu : 0 ≤ u)
    (hx : Small (R * u) x) (hy : Small (R * u) y) :
    Small (R ^ 9 * u ^ 2) (P.stage.gate x y) := by
  have hR₀ := zero_le_one.trans hR
  let V := R * (R * (R * u))
  have hV : 0 ≤ V := by positivity
  intro k σ
  have hv (z : Fin P.q → 𝓞 K) (hz : Small (R * u) z) (i) :
      ‖embO σ ((P.stage.M *ᵥ z) i)‖ ≤ V := by
    rw [mulVec, dotProduct]
    refine P.sum_le hq (by positivity) (fun j => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul (hM i j σ) (hz j σ) (norm_nonneg _) hR₀
  rw [Stage.gate, Stage.mul, show R ^ 9 * u ^ 2 = R * (R * (R * (V * V))) by unfold V; ring]
  refine P.sum_le hq (by positivity) (fun i =>
    P.sum_le hq (by positivity) (fun j => ?_))
  have h := mul_le_mul (hv x hx i) (hv y hy j) (norm_nonneg _) hV
  split_ifs
  · rw [map_mul, norm_mul]
    exact h.trans (le_mul_of_one_le_left (by positivity) hR)
  · rw [map_mul, norm_mul, map_mul, norm_mul]
    exact mul_le_mul (hd σ) h (by positivity) hR₀
  · rw [map_zero, norm_zero]
    positivity

private theorem tame {B ε C c : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
    (hs : P.S.Bounds B ε C)
    (hR' : C + B ≤ R) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R) (hc : R ^ 9 ≤ exp c)
    (n : ℕ) : P.stage.Tame (P.leaf n) c := by
  have hx := P.signal_le hB hlo hs (zero_le_one.trans hR) hR' n
  constructor
  · intro σ x i
    rw [exp_add, mul_comm]
    exact (hx x i σ).trans (mul_le_mul_of_nonneg_right
      ((le_self_pow₀ hR (by decide)).trans hc) (exp_pos _).le)
  · intro σ x y i
    rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
    have hM : ∀ i, Small R (P.S.M i) := fun i j τ =>
      (hs.mat i j τ).trans ((le_add_of_nonneg_right hB).trans hR')
    exact (P.gate_le hR hq hM hd (exp_pos _).le (hx x) (hx y) i σ).trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end

end Setup

private theorem rate_pow (g : Rate) :
    g.r 100000000 ^ 9 ≤ exp (g.r 10) := by
  rw [g.r_pow, ← log_le_iff_le_exp (by positivity), g.log_r]
  have h1 : ((100000000 * (9 : ℤ) : ℤ) : ℝ) ≤ g.r 1 :=
    le_trans (by norm_num) g.big.le
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by
      rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)))

/-- Static constraints are achievable, independently of angle. -/
public theorem exists_setup (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∀ a : Angle, ∃ P : Setup K D, P.angle = a ∧ P.Static g ε := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨v, C, _hC, b, hb, hs⟩ := exists_shapes (K := K) (one_pos.trans hD) hB hε
  obtain ⟨M, hM⟩ := Finite.exists_le L.m
  obtain ⟨E, hE⟩ := Finite.exists_le fun σ => ‖embO σ L.δ‖
  filter_upwards [Rate.big_n b, Rate.big_n M, Rate.big_r E,
    Rate.big_r (C + B), Rate.big_r (start v), Rate.big_r (log (Nat.card (Res v))),
    Rate.big_r (finrank ℚ K * log D)] with g hb' hm he hc hw hl hd a
  obtain ⟨S, hS⟩ := hs _ (g.n_pos 10000000)
  let P : Setup K D := ⟨a, _, Nat.mul_pos (g.n_pos _) hb, v, L, S⟩
  have hq : P.q ≤ g.n 100000000 := (Nat.mul_le_mul_left _ hb').trans (by
    rw [← g.n_add]; exact g.n_strictMono.monotone (by decide))
  have hr : g.r 1 ≤ g.r 100000000 := g.r_strictMono.monotone (by decide)
  refine ⟨P, rfl, {
    q_lo := Nat.le_mul_of_pos_right _ hb
    q_hi := hq
    m_le := fun i => (hM i).trans hm
    step_log := hd
    launch_log := hl
    width_zero := ?_
    shaped := P.shaped hB hlo hS
    tame := P.tame ?_ ?_ hB hlo hS (hc.trans hr)
      (fun σ => (hE σ).trans (he.trans hr)) (rate_pow g)
  }⟩
  · rw [P.leaf_zero, P.S.width P.pos]
    exact hw.trans (g.r_strictMono.monotone (by decide))
  · rw [← g.r_zero]
    exact g.r_strictMono.monotone (by decide)
  · exact (Nat.cast_le (α := ℝ)).mpr hq |>.trans_eq (g.cast_n _)

end OAI.NumberTheory.Beal.Width
end

end

section
-- merged from OAI.NumberTheory.Beal.Width.Algebra

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Matrix

variable {K : Type} [Field K] {q : ℕ}

def twist (S : Stage K q) (k i j : Fin q) : 𝓞 K :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0

theorem mul_sum (S : Stage K q) (x y) (k) :
    S.mul x y k = ∑ i, ∑ j, twist S k i j * (x i * y j) := by
  simp [Stage.mul, twist, ite_mul]

variable [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

theorem gate_mix (x y z w k) :
    P.stage.gate (P.mix x z) (P.mix y w) k =
      D ^ 2 * P.stage.gate x y k +
      D * P.stage.gate x (P.L.signal w) k +
      P.stage.gate (P.L.signal z) (P.mix y w) k := by
  have h (x z) : P.mix x z = (D : 𝓞 K) • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact ordinary convolution at launch. -/
theorem launch_red (x : Bool × Fin P.S.d → Res P.aux) (k : Fin P.q) :
    Res.red P.aux (P.stage.gate (P.S.sig (fun i => x (false, i)))
      (P.S.sig (fun i => x (true, i))) k) = Segre.coeff x k := by
  have h := P.S.len
  have hd : P.S.d ≤ P.q := by omega
  have miss (i : Fin P.q) (hi : i ∉ Set.range (Fin.castLE hd)) :
      ¬i.val < P.S.d := fun e => hi ⟨⟨_, e⟩, rfl⟩
  simp only [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target, Segre.coeff]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun i hi => ?_) (fun i => ?_)
  · simp [miss i hi]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [miss j hj]
  have e : i.val + j.val ≠ k.val + P.q := by omega
  by_cases a : i.val + j.val = k.val
  · simp [twist, a]
  · simp [twist, a, e]

/-! ### Carry expansion of pre-gate inputs -/

def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩

private theorem twist_slot (r a b : ℕ) :
    ∃ c : ℕ, (a + b) / P.q = a / P.q + b / P.q + c ∧
      twist P.stage (P.slot r) (P.slot a) (P.slot b) =
        if (a + b) % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine ⟨_, Nat.add_div P.pos, ?_⟩
  have hr := Nat.mod_lt r P.pos
  simp only [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  · simp [hc, not_le.mpr hc, show a % P.q + b % P.q ≠ r % P.q + P.q by omega]
  · have he : a % P.q + b % P.q - P.q = r % P.q ↔
        a % P.q + b % P.q = r % P.q + P.q := by omega
    simp [hc, le_of_not_gt hc, he, show a % P.q + b % P.q ≠ r % P.q by omega]
    split <;> simp_all

abbrev N (i : P.L.ι) := P.L.len P.q i

abbrev Idx (i : P.L.ι) := Fin (P.N i) ⊕ Fin P.q

def deg {i : P.L.ι} : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val

variable (i : P.L.ι)

/-- Terms: one per low digit, plus a remainder per coordinate. -/
def term (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) : P.Idx i → 𝓞 K
  | .inl a => P.L.δ ^ (a.val / P.q) * P.L.rep i (z i a)
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        ∑ k : Fin (P.L.m i), P.L.δ ^ k.val * P.L.rep i (z i (finProdFinEquiv (k, j)))

private theorem term_mem (x z) (a : P.Idx i) :
    P.term i x z a ∈ P.L.prime i ^ (P.deg a / P.q) := by
  cases a with
  | inl a => exact Ideal.mul_mem_right _ _ (P.L.delta_pow_mem i _)
  | inr j =>
    have hd : (P.N i + j.val) / P.q = P.L.m i := by
      rw [N, Low.len, mul_comm, Nat.mul_add_div P.pos, Nat.div_eq_of_lt j.isLt, add_zero]
    rw [term, deg, hd]
    have h : (P.stage.M *ᵥ P.mix x z) j - P.L.signal z j ∈ P.L.prime i ^ P.L.m i := by
      refine (P.L.dvd_iff _).mp ?_ i
      rw [← sub_add_sub_cancel _ (P.mix x z j)]
      exact dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) (P.S.sub_dvd ..))
        (by rw [mix, add_sub_cancel_right]; exact dvd_mul_right _ _)
    rw [← sub_add_sub_cancel _ (P.L.signal z j)]
    exact add_mem h (P.L.signal_lead z j i)

private theorem sum_term (x z) (j : Fin P.q) :
    (∑ a, if P.slot (P.deg a) = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j := by
  have s1 (k : Fin (P.L.m i)) (j : Fin P.q) :
      P.slot (finProdFinEquiv (k, j)).val = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, j))
  have s2 (j : Fin P.q) : P.slot (P.N i + j.val) = j := by
    ext
    rw [slot]
    change _ % _ = _
    rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 (k : Fin (P.L.m i)) (j : Fin P.q) :
      (finProdFinEquiv (k, j)).val / P.q = k.val :=
    congrArg (fun a => a.1.val) (finProdFinEquiv.symm_apply_apply (k, j))
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp (finProdFinEquiv
    (m := P.L.m i) (n := P.q)), Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, add_sub_cancel]

/-- Single summand contributed by indices `a,b`, before clipping. -/
def contrib (x y : Fin P.q → 𝓞 K) (z w : P.L.Digits P.q) (r : ℕ)
    (a b : P.Idx i) : 𝓞 K :=
  twist P.stage (P.slot r) (P.slot (P.deg a)) (P.slot (P.deg b)) *
    (P.term i x z a * P.term i y w b)

private theorem gate_contrib (x y) (z w) (r : ℕ) :
    P.stage.gate (P.mix x z) (P.mix y w) (P.slot r) =
      ∑ a, ∑ b, P.contrib i x y z w r a b := by
  have row (j : Fin P.q) :
      (∑ k, twist P.stage (P.slot r) j k *
        ((P.stage.M *ᵥ P.mix x z) j * (P.stage.M *ᵥ P.mix y w) k)) =
      ∑ b, twist P.stage (P.slot r) j (P.slot (P.deg b)) *
        ((P.stage.M *ᵥ P.mix x z) j * P.term i y w b) := by
    simp only [← P.sum_term i y w, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  simp only [Stage.gate, mul_sum, row]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_comm (f := fun b a => P.contrib i x y z w r a b))
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [← P.sum_term i x z, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  simp [contrib]

private theorem contrib_high (x y) (z w) (r : ℕ) (a b : P.Idx i)
    (h : r < P.deg a + P.deg b) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r a b) = 0 := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r (P.deg a) (P.deg b)
  rw [contrib, ht]
  split
  · rename_i he
    have hs : r / P.q < (P.deg a + P.deg b) / P.q := by
      apply lt_of_not_ge
      intro hf
      have e := Nat.mul_le_mul_left P.q hf
      apply h.not_ge
      simpa only [Nat.mod_add_div] using Nat.add_le_add he.le e
    rw [Low.clip_zero]
    apply Ideal.pow_le_pow_right hs
    rw [hc, pow_add, pow_add, mul_comm _ (_ ^ c)]
    exact Ideal.mul_mem_mul (P.L.delta_pow_mem ..)
      (Ideal.mul_mem_mul (P.term_mem ..) (P.term_mem ..))
  · rw [zero_mul, map_zero]

private theorem contrib_head (x y) (z w) (r : ℕ) (a b : Fin (P.N i)) (h : a.val + b.val = r) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r (.inl a) (.inl b)) =
      P.L.insertLast i (r / P.q) (z i a * w i b) := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r a.val b.val
  rw [contrib, deg, deg, term, term, ht, ite_eq_left (by rw [h])]
  conv_rhs =>
    rw [← P.L.red_rep i (z i a), ← P.L.red_rep i (w i b), ← map_mul, Low.insertLast_red]
  rw [h] at hc
  congr 1
  rw [hc, pow_add, pow_add]
  ac_rfl

end Setup

/-- Gradient weights for inputs to a length-`n` convolution. -/
def wi (n a : ℕ) := 2 * n - 1 - 2 * a
/-- Gradient weights for outputs. -/
def wo (n r : ℕ) := 2 * n - 1 - r

namespace Setup
variable (P : Setup K D) (i : P.L.ι)

/-- Reading a gate through output digit of degree `r`. This equals the
pure convolution of low digits plus terms whose combined input weights
strictly exceed the output threshold. (The high remainder terms have
weight zero.) -/
theorem carry (x : Bool → Fin P.q → 𝓞 K) (z : Bool → P.L.Digits P.q)
    (r : ℕ) (hr : r < 2 * P.N i - 1) :
    P.L.clip i (r / P.q)
      (P.stage.gate (P.mix (x false) (z false)) (P.mix (x true) (z true)) (P.slot r)) =
    P.L.insertLast i (r / P.q) (Segre.coeff (fun v : Bool × Fin (P.N i) => z v.1 i v.2) r) +
      ∑ a, ∑ b,
        if 2 * wo (P.N i) r < wi (P.N i) (P.deg a) + wi (P.N i) (P.deg b) then
          P.L.clip i (r / P.q) (P.contrib i (x false) (x true) (z false) (z true) r a b)
        else 0 := by
  rw [P.gate_contrib i, ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high (a : P.Idx i) (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a := by
    cases a with
    | inl a => exact (ha ⟨_, rfl⟩).elim
    | inr j => exact Nat.le_add_right ..
  unfold wo wi
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun a => ?_)
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high a ha; omega)
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun b => ?_)
  · intro b hb
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high b hb; omega)
  rw [deg, deg]
  split
  · rename_i h
    rw [ite_eq_right (by omega), sub_zero, P.contrib_head _ _ _ _ _ _ _ _ h]
  rw [map_zero]
  split
  · exact (sub_self _).symm
  rw [sub_zero]
  exact (P.contrib_high i _ _ _ _ _ _ _ (by rw [deg, deg]; omega)).symm

end Setup

end OAI.NumberTheory.Beal.Width
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open Real

def ig (n : ℕ) (s : ℝ) (a : ℕ) := 2 * s * wi n a

def og (n : ℕ) (s H : ℝ) (r : ℕ) := 2 * s * wo n r + H

def widen (g : Angle) (x : ℝ) := (1 + 2 * g.η) * x

def cap (g : Angle) (n : ℕ) (H : ℝ) (a : ℕ) := widen g (ig n (2 * H) a + H)

/-- Height at middle degree. -/
def center (n : ℕ) (s : ℝ) := 2 * s * n

variable {n : ℕ} {s H : ℝ}

theorem ig_nonneg (hs : 0 ≤ s) (n a : ℕ) : 0 ≤ ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : 0 ≤ s) (a : Fin n) : 2 * s ≤ ig n s a :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ wi n a by unfold wi; omega))

theorem ig_high {a : ℕ} (ha : n ≤ a) : ig n s a = 0 := by
  rw [ig, show wi n a = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]

theorem center_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ center n s := by
  unfold center; positivity

theorem ig_rev (s) (a : Fin n) :
    ig n s a + ig n s a.rev = 2 * center n s := by
  have h : wi n a + wi n a.rev = 2 * n := by
    unfold wi
    rw [Fin.val_rev]
    omega
  rw [ig, ig, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, center]
  ring

theorem og_rev (s H) (r : Fin (2 * n - 1)) :
    og n s H r + og n s H r.rev = 2 * (center n s + H) := by
  have h : wo n r + wo n r.rev = 2 * n := by
    unfold wo
    rw [Fin.val_rev]
    omega
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat,
    center]
  ring

@[simp] theorem og_zero (n : ℕ) (H : ℝ) (r : ℕ) : og n 0 H r = H := by simp [og]

@[simp] theorem ig_zero (n a : ℕ) : ig n 0 a = 0 := by simp [ig]

/-- Correction terms at scale `s ≥ H` are covered by input gradients. -/
theorem correction_le (hs : 0 ≤ s) (hs' : H ≤ s) {a b r : ℕ}
    (h : 2 * wo n r < wi n a + wi n b) :
    2 * og n s H r ≤ ig n s a + ig n s b := by
  have h' : (2 : ℝ) * wo n r + 1 ≤ wi n a + (wi n b : ℝ) := by exact_mod_cast h
  unfold og ig
  linarith only [hs', mul_le_mul_of_nonneg_left h' hs]

/-- If the input gradients are bumped up by `H`, they cover
the output height also on the leading terms. -/
theorem leading_eq (s H) (a b : Fin n) :
    2 * og n s H (a.val + b.val) = (ig n s a + H) + (ig n s b + H) := by
  have h : wi n a + wi n b = 2 * wo n (a.val + b.val) := by unfold wi wo; omega
  rw [og, ig, ig, add_add_add_comm _ H, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable (g : Angle)

@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _

theorem widen_mono : Monotone (widen g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (by have := g.pos; positivity)

theorem le_widen (hx : 0 ≤ s) : s ≤ widen g s :=
  le_mul_of_one_le_left hx (by linarith [g.pos])

/-- Widening compensates for angular loss. -/
theorem widen_compensates (hx : 0 ≤ s) :
    s ≤ (1 - g.η) * widen g s := by
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith only [mul_nonneg g.pos.le (show 0 ≤ 1 - 2 * g.η by linarith [g.small])]

theorem le_cap (hH : 0 ≤ H) (n a : ℕ) : widen g (ig n (2 * H) a) ≤ cap g n H a :=
  widen_mono g (le_add_of_nonneg_right hH)

theorem cap_nonneg (hH : 0 ≤ H) (n a : ℕ) : 0 ≤ cap g n H a := by
  rw [← widen_zero g]
  exact (widen_mono g (ig_nonneg (by positivity) n a)).trans (le_cap g hH n a)

/-- Reverse both input strings to reverse the convolution output. -/
theorem coeff_rev {F : Type} [NonUnitalNonAssocSemiring F] (x : Bool × Fin n → F)
    (r : Fin (2 * n - 1)) :
    Segre.coeff (fun v => x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  unfold Segre.coeff
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ (fun b => ?_))
  have e : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val := by
    rw [Fin.val_rev, Fin.val_rev, Fin.val_rev]
    omega
  simp only [e]
  rfl

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def seg (n : ℕ) (H h : ℝ) :=
  H * g.ω * h * (2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)))

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def val (n : ℕ) (H h : ℝ) :=
  seg g n H h + center n H * g.ω * (2 * n * h)

/-- Budget for the input taps at the right endpoint. -/
def spent (n : ℕ) (H h : ℝ) :=
  ∑ v : Bool × Fin n, cap g n H v.2 * g.ω * h

/-- Gain after interpolation, per prime in the low digits. -/
def gain (n : ℕ) (H h : ℝ) :=
  2 * val g n H h - spent g n H h

private theorem sum_ig (n : ℕ) (s : ℝ) :
    ∑ a : Fin n, ig n s a = n * center n s := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  calc
    _ = (∑ a : Fin n, ig n s a) + ∑ a : Fin n, ig n s a.rev := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (fun a : Fin n => ig n s a.rev)
        (fun a => ig n s a) (fun _ => rfl)]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem spent_eq (n : ℕ) (H h : ℝ) :
    spent g n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g.η) * g.ω * h := by
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [cap, widen, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ig, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  unfold center
  ring

/-- The two losses, square-root and angular. -/
def loss (u : ℝ) := (22 * g.η + 4 * (g.η * u)) * u + 2 * √u

theorem gain_eq (n : ℕ) (H h : ℝ) :
    gain g n H h =
      g.ω * h * (2 * n * H - H * loss g (2 * n)) := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring

theorem gain_le_seg (n : ℕ) {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) :
    gain g n H h ≤ seg g n H h := by
  have e : 2 * (n : ℝ) - loss g (2 * n) ≤
      2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)) := by
    have hp := g.pos
    unfold loss
    linarith only [show 0 ≤ (12 * g.η + 4 * (g.η * (2 * n))) * (2 * n) + √(2 * (n : ℝ))
      by positivity]
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc, seg]
  exact mul_le_mul_of_nonneg_left e (by have := g.omega_pos; positivity)

/-! ### Price target -/

open NumberField WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

def Setup.totalGain (P : Setup K D) (H : ℝ) :=
  ∑ i, gain P.angle (P.N i) H (log (Nat.card (P.L.k i)))

/-- Parameters for the width step. -/
structure Run (P : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : 0 ≤ H
  l : A → Leaf K P.q
  B : Matrix A A (𝓞 K)
  unit : IsUnit B
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  s : A → Multiset (Slot K)
  top : ℝ
  top_le : top ≤ H

namespace Run

variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

def old := P.packet r.l
def large := P.packet (fun a => P.expand (r.l a))

def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (fun _ => r.H) (D ^ 2)

end Run

/-- Claims about the genuine cold budgets; the remaining reduction
to the width API is elementary. -/
structure Pricing (c : Cost K) : Prop where
  launch {D : ℕ} (P : Setup K D) (t : ℝ) (ht : 0 ≤ t) :
    seg P.angle P.S.d t (log (Nat.card (Res P.aux))) ≤
      c ((P.packet (fun _ : Unit => P.S.leaf)).taps 1 (fun _ => t))
  step {D : ℕ} {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A) :
    c r.base + Fintype.card A * P.totalGain r.H ≤ c (r.core + r.reserve)
  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))

end OAI.NumberTheory.Beal.Width
