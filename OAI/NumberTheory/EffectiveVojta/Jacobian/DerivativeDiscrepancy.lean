module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.AugmentedDiscrepancy
public import OAI.NumberTheory.EffectiveVojta.Jacobian.GluingSeed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.EffectiveVojta.Jacobian.RowTransference
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.EffectiveVojta.Jacobian.BasePowers
import OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealIdentity
import OAI.NumberTheory.EffectiveVojta.Jacobian.WittJets
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
public import OAI.Algebra.ZModCast
public import OAI.Analysis.RealBounds

section
-- merged from OAI.NumberTheory.EffectiveVojta.Jacobian.ShortRows

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

@[expose] public section

/-- Degree cutoff for elimination. -/
def cut (A : ℝ) : ℝ := exp^[3] A

/-- Parameter assumptions for augmenting. -/
structure Setup (A D κ H c B K : ℝ) : Prop extends Scale B K H where
  hA : 10 ^ 10 ≤ A
  hD : cut A ≤ D
  hκ : κ ≤ 1 / exp^[30] K
  sep : exp (exp (cut A)) ≤ B
  hc : 1 ≤ c
  hc' : c ≤ B / 100

abbrev M := Mon S.τ ⌊cut A⌋₊

/-- Augmented variables apart from the digit base. -/
abbrev Vars := S.σ ⊕ M S ⊕ (M S × M S) ⊕ (M S × M S)

abbrev Vars' := Option (Vars S)

def seed (i : S.σ) : Vars' S := some (.inl i)
def u (i : M S) : Vars' S := some (.inr (.inl i))
def v (i j : M S) : Vars' S := some (.inr (.inr (.inl (i, j))))
def w (i j : M S) : Vars' S := some (.inr (.inr (.inr (i, j))))

/-- Vector of scaled monomial values. -/
def atom (x : S.σ → ℤ) : M S → ℤ :=
  x S.b • evalVec _ (x ∘ S.project)

/-- New label predicate imposing the integer row equations. -/
def label (L : ℕ) (z : Vars' S → ℤ) : Prop :=
  S.label (z ∘ seed S) ∧
    ∀ i j, z (v S i j) = z (u S i) * atom S (z ∘ seed S) j +
      z none ^ L * z (seed S S.d) * z (w S i j)

def mat (z : Vars' S → ℤ) : Matrix (M S) (M S) ℤ :=
  Matrix.of (fun i j => z (v S i j))

open scoped Classical in
/-- Target prepared for the discrepancy. -/
structure Target (B K : ℝ) where
  L : ℕ
  hL : L ≤ K * B
  z : Vars' S → ℤ
  good : label S L z
  old : z ∘ seed S = S.z₀
  small : ∀ i, |(z i : ℝ)| ≤ exp (B * H)
  base : (z none : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K))
  T : ℝ
  hT : 1 ≤ T
  hT' : T ≤ B
  value : |(↑(z none ^ L * z (seed S S.d)) : ℝ)| = exp (T * H)
  short : ∀ i j, sizes H z (v S i j) ≤ T - 1 / B
  det : (mat S z).det ≠ 0

end

private def pack (θ : ℤ) (x : S.σ → ℤ) (U : M S → ℤ) (V W : M S → M S → ℤ) :
    Vars' S → ℤ :=
  fun k =>
    k.elim θ (Sum.elim x (Sum.elim U (Sum.elim (Function.uncurry V) (Function.uncurry W))))

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

private lemma cut_ge : A ≤ cut A := tower (Nat.zero_le 3) _

namespace Setup

include g

public lemma Apos : 0 < A := lt_of_lt_of_le (by norm_num) g.hA

public lemma cut_nonneg : 0 ≤ cut A := g.Apos.le.trans cut_ge

public lemma cutB : cut A + 1 ≤ B :=
  (Real.add_one_le_exp _).trans ((OAI.Analysis.self_le_exp _).trans g.sep)

private lemma gap : (1 + cut A) * A ≤ B / 100 := by
  scl only [g.hA, cut_ge (A := A), g.sep]

private lemma gap' : A ≤ B / 100 :=
  (le_mul_of_one_le_left g.Apos.le (le_add_of_nonneg_right g.cut_nonneg)).trans g.gap

public lemma AB : A ≤ B :=
  cut_ge.trans ((le_add_of_nonneg_right zero_le_one).trans g.cutB)

private lemma card_bound : (card (M S) : ℝ) ≤ (cut A + 1) ^ card S.τ := by
  calc
    _ ≤ ((⌊cut A⌋₊ : ℝ) + 1) ^ card S.τ := by exact_mod_cast Mon.card_le S.τ ⌊cut A⌋₊
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.floor_le g.cut_nonneg) _) _

public lemma card_vars : card (Vars S) ≤ B := by
  unfold Vars
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
  scl only [S.cardσ, S.cardτ, g.card_bound S, g.hA, cut_ge (A := A), g.sep]

private lemma card_M : card (M S) ≤ B := by
  have h := g.card_vars S
  unfold Vars at h
  rw [Fintype.card_sum, Fintype.card_sum] at h
  exact (Nat.cast_le.mpr ((Nat.le_add_right ..).trans (Nat.le_add_left ..))).trans h

end Setup

private lemma atom_congr {x y : S.σ → ℤ} {q : ℤ}
    (h : ∀ j, x j ≡ y j [ZMOD q]) (i : M S) :
    atom S x i ≡ atom S y i [ZMOD q] := by
  simp only [atom, Pi.smul_apply, smul_eq_mul, evalVec_prod]
  exact (h _).mul (Finset.prod_hom_rel (by rfl) fun _ _ _ => ((h _).pow _).mul)

include g

private lemma atom_small {x : S.σ → ℤ} {J : ℝ} (hJ : 0 ≤ J)
    (hx : ∀ j, |(x j : ℝ)| ≤ exp (A * J)) (i : M S) :
    |(atom S x i : ℝ)| ≤ exp (B / 100 * J) := by
  have hann := mul_nonneg g.Apos.le hJ
  rw [atom, Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  calc
    _ ≤ exp (A * J) * exp (A * J) ^ ⌊cut A⌋₊ := by
      refine mul_le_mul (hx _) ?_ (abs_nonneg _) (Real.exp_pos _).le
      rw [← Int.norm_eq_abs]
      apply norm_evalVec_le (Real.one_le_exp hann)
      intro
      rw [Int.norm_eq_abs]
      exact hx _
    _ ≤ exp ((1 + cut A) * A * J) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
        mul_assoc, add_mul, one_mul]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.floor_le g.cut_nonneg) hann)
    _ ≤ _ := Real.exp_monotone (mul_le_mul_of_nonneg_right g.gap hJ)

private lemma atom_avoid (b : M S → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ exp (H / c)) (h : b ⬝ᵥ atom S S.z₀ = 0) :
    b = 0 := by
  rw [atom, dotProduct_smul, smul_eq_mul, ← eval_fromCoeffs] at h
  have hz := (mul_eq_zero.mp h).resolve_left S.hb
  have deg := totalDegree_fromCoeffs b
  suffices fromCoeffs b = 0 by
    rw [← coeffVec_fromCoeffs b, this, map_zero]
  by_contra hn
  refine S.avoid _ hn ?_ ?_ hz
  · exact (Nat.cast_le.mpr deg).trans ((Nat.floor_le g.cut_nonneg).trans g.hD)
  intro i
  by_cases hi : i ∈ (fromCoeffs b).support
  · let m : M S := ⟨i, (MvPolynomial.le_totalDegree hi).trans deg⟩
    change |(↑(coeffVec _ (fromCoeffs b) m) : ℝ)| ≤ _
    rw [coeffVec_fromCoeffs]
    exact hb m
  · rw [MvPolynomial.notMem_support_iff.mp hi, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

/-! ## Target -/

/-- Pick the digit base and exponent so the modulus is much bigger than all
scaled monomial values. -/
private lemma modulus :
    ∃ (θ : ℤ) (L : ℕ) (T : ℝ), (θ : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K)) ∧
      L ≤ K * B ∧ B / 10 ≤ T ∧ T ≤ B ∧
      |(↑(θ ^ L * S.z₀ S.d) : ℝ)| = exp (T * H) := by
  let θ := ⌈exp (H / K)⌉
  let L := ⌈K * B / 10⌉₊
  have lo : exp (H / K) ≤ θ := Int.le_ceil _
  have hi : (θ : ℝ) ≤ 2 * exp (H / K) := by
    rw [two_mul]
    exact (Int.ceil_lt_add_one _).le.trans (add_le_add le_rfl
      (Real.one_le_exp (div_nonneg g.Hpos.le g.Kpos.le)))
  have pos : (0 : ℝ) < θ := (Real.exp_pos _).trans_le lo
  let t : ℝ := ↑(θ ^ L * S.z₀ S.d)
  have ne : t ≠ 0 := by
    unfold t
    exact_mod_cast mul_ne_zero (pow_ne_zero L (show θ ≠ 0 by exact_mod_cast pos.ne')) S.hd
  -- Thus θ^L on its own suffices for the lower bound, while d contributes
  -- at most A ≤ B/100 on the log/H scale.
  refine ⟨θ, L, log t / H, ⟨lo, hi⟩, ?_, ?_, ?_, ?_⟩
  · scl unfold [L] only [g.oneK, g.hB]
  · scl unfold [t, L] only [lo, g.Kpos, g.Hpos, g.hB, S.hd]
  · scl unfold [t, L] only [pos, hi, g.oneK, g.KH, g.hB, S.small S.d, g.gap']
  · rw [div_mul_cancel₀ _ g.Hpos.ne', Real.exp_log_eq_abs ne]

/-- Construct the augmented target by short rows. -/
public theorem target : Nonempty (Target S B K) := by
  classical
  obtain ⟨θ, L, T, hθ, hL, lo, hi, val⟩ := modulus S g
  let t := θ ^ L * S.z₀ S.d
  have ht : t ≠ 0 := Int.cast_ne_zero.mp (abs_ne_zero.mp (val ▸ (Real.exp_pos _).ne'))
  -- Apply transference with exclusion radius exp(H/c) and shortness ratio exp(−H/B).
  have size : card (M S) * exp (H / c) * exp (B / 100 * H) < |(t : ℝ)| := by
    rw [val]
    scl only [g.card_M S, g.hB, g.hc, lo, g.BK, g.KH]
  have margin : (card (M S) : ℝ) ^ 3 * |(t : ℝ)| / exp (H / c) <
      exp ((T - 1 / B) * H) / 2 := by
    -- After canceling the modulus, the exclusion radius covers the remaining factors.
    rw [val, sub_mul, Real.exp_sub, div_div,
      div_lt_div_iff₀ (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)),
      mul_comm _ (exp (T * H)), mul_assoc, mul_lt_mul_iff_right₀ (Real.exp_pos _)]
    scl only [g.card_M S, g.hB, g.hc, g.hc', g.expB.trans g.KH]
  have gap : T - 1 / B ≤ T := sub_le_self _ (one_div_nonneg.mpr g.Bpos.le)
  obtain ⟨V, U, W, det, eqn, hV, hU, hW⟩ := exists_short_rows ht
    (atom_small S g g.Hpos.le S.small) (Real.exp_pos _) size (atom_avoid S g)
    ((Real.exp_monotone (mul_le_mul_of_nonneg_right gap g.Hpos.le)).trans val.ge) margin
  have one : 1 ≤ T := by linarith only [g.hB, lo]
  refine ⟨⟨L, hL, pack S θ S.z₀ U V W, ⟨S.good, eqn⟩, rfl, ?_, hθ, T, one, hi, val,
    fun i j => sizes_le g.Hpos
      (sub_nonneg.mpr ((div_le_one_of_le₀ g.oneB g.Bpos.le).trans one)) (hV i j), det⟩⟩
  have advance {r} (hr : r ≤ B) : exp (r * H) ≤ exp (B * H) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_right hr g.Hpos.le)
  rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
  · change |(θ : ℝ)| ≤ _
    scl only [hθ.1, hθ.2, g.oneK, g.KH, g.hB]
  · exact (S.small i).trans (advance g.AB)
  · exact ((hU i).trans val.le).trans (advance hi)
  · exact (hV i j).trans (advance (gap.trans hi))
  · exact (hW i j).trans (by scl only [g.hB, g.BK, g.KH])

/-! ## Lift -/

omit g in
private lemma lift_bound (h : Scale B K H) {J : ℝ} (hJ : 1 ≤ J)
    {L : ℕ} (hL : L ≤ K * B)
    {θ d u a w : ℤ} (hθ : |(θ : ℝ)| ≤ exp (B * J)) (hd : |(d : ℝ)| ≤ exp (B * J))
    (hu : |(u : ℝ)| ≤ exp (B * J)) (ha : |(a : ℝ)| ≤ exp (B * J))
    (hw : |(w : ℝ)| ≤ exp (B * J)) :
    |(↑(u * a + θ ^ L * d * w) : ℝ)| ≤ exp (K ^ 2 * J) := by
  push_cast
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  let R := exp (B * J)
  calc
    _ ≤ R * R + R ^ L * R * R := by
      dsimp [R]
      gcongr
    _ ≤ _ := by scl unfold [R] only [h.hB, h.expB, hJ, hL]

/-- Extend a seed lift by reducing `θ`, `u` and `w` into small ranges and
defining `v` by the row equation. -/
public theorem lift (t : Target S B K) (ℓ : ℕ) (hℓ : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ S.e) :
    ∃ z, label S t.L z ∧ (∀ i, z i ≡ t.z i [ZMOD (ℓ : ℤ) ^ S.s]) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (K ^ 2 * liftBound K H ℓ) := by
  obtain ⟨x, hx, dvd, small⟩ := S.lift ℓ hℓ he
  let q := (ℓ : ℤ) ^ S.s
  let r (i) := t.z i % q
  let V (i j) := r (u S i) * atom S x j + r none ^ t.L * x S.d * r (w S i j)
  refine ⟨pack S (r none) x (fun i => r (u S i)) V (fun i j => r (w S i j)),
    ⟨hx, fun _ _ => rfl⟩, ?_, ?_⟩
  · have red (i) : r i ≡ t.z i [ZMOD q] := Int.mod_modEq ..
    have old (i) : x i ≡ (t.z ∘ seed S) i [ZMOD q] := t.old ▸ (Int.modEq_iff_dvd.mpr (dvd i)).symm
    rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
    exacts [red none, old i, red (u S i), by
      change V i j ≡ t.z (v S i j) [ZMOD q]
      rw [t.good.2 i j]
      exact ((red _).mul (atom_congr S old j)).add ((((red none).pow _).mul (old S.d)).mul (red _)),
      red (w S i j)]
  · have hJ := g.one_le_liftBound ℓ
    have inc {a b} (h : a ≤ b) : exp (a * liftBound K H ℓ) ≤ exp (b * liftBound K H ℓ) :=
      Real.exp_monotone (mul_le_mul_of_nonneg_right h (zero_le_one.trans hJ))
    have old (i) : |(x i : ℝ)| ≤ exp (A * liftBound K H ℓ) := (small i).trans <| by
      grw [liftBound, g.hκ, one_div_mul_eq_div]
      exacts [g.Hpos.le, g.Apos.le]
    have seed_small (i) := (old i).trans (inc g.AB)
    have red (i) : |(r i : ℝ)| ≤ exp (B * liftBound K H ℓ) :=
      g.abs_residue hℓ.pos (S.hs'.trans g.AB) _
    have step := inc (g.BK.trans (le_self_pow₀ g.oneK (by decide : 2 ≠ 0)))
    rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
    exacts [(red none).trans step, (seed_small i).trans step, (red (u S i)).trans step,
      lift_bound g.toScale hJ t.hL (red none) (seed_small S.d) (red (u S i))
        ((atom_small S g (zero_le_one.trans hJ) old j).trans (inc (by linarith only [g.hB])))
        (red (w S i j)), (red (w S i j)).trans step]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end

end

/-!
# Pairing the elimination identity with short rows

For any finite set of labels, arbitrarily large primes admit an identity
relating a base polynomial of low degree to invariant derivatives of the seed.
Pairing its coefficients with a short row ensures nonvanishing at the target.
On jets at the chosen labels this pairing multiplies the base polynomial by
a row-dependent factor modulo `θ^L * d`. The derivative terms supply the
remaining discrepancy.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Preparation OAI.NumberTheory.ABC.Witt MvPolynomial Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {A D κ H c B K : ℝ}

section
variable (S : SeedData A D κ H c)
variable {p : ℕ}

local notation "R" => WP (Vars' S) S.s (ZMod p)
local notation "Q" => lastWeight p S.s
local notation "X'" => basePower p S.s (ι := Vars' S)
local notation "baseArgs" => X' ∘ seed S ∘ S.project

/-! ## Pairing -/

/-- Pair a coefficient vector with the base powers in a row of variables. -/
private def pair (a : M S → ZMod p) (f : M S → Vars' S) : R :=
  ∑ j, C (a j) * X' (f j)

private lemma deg_pair (a : M S → ZMod p) (f : M S → Vars' S) (hB : 1 ≤ B) :
    Deg (wt p) (B * Q) (pair S a f) :=
  Deg.sum fun _ _ => ((deg_basePower _ _ _).mono
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hB)).C_mul _

private lemma short_pair (t : Target S B K) (a : M S → ZMod p) (i : M S) :
    Deg (scaledWt p (sizes H t.z)) ((t.T - 1 / B) * Q) (pair S a (v S i)) := by
  refine Deg.sum fun j _ => ((deg_basePower_of_weight _ _ _ _).mono ?_).C_mul _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa [scaledWt, wt] using t.short i j

variable [Fact p.Prime]

open scoped Classical in
-- For a nonzero vector, some pairing is nonzero at the target.
private lemma choose_row (t : Target S B K) (h : ((mat S t.z).det : ZMod p) ≠ 0)
    (a : M S → ZMod p) (ha : a ≠ 0) :
    ∃ i, waeval (center p S.s t.z) (pair S a (v S i)) ≠ 0 := by
  rw [Int.cast_det] at h
  by_contra! hall
  refine ha (Matrix.eq_zero_of_mulVec_eq_zero h (funext fun i => ?_))
  rw [Matrix.mulVec, dotProduct_comm]
  simpa [pair, eval_basePower, dotProduct, mat] using hall i

-- The row equations of labels read off as jet congruences since the base powers have
-- constant jets.
private lemma jet_entry {L : ℕ} {z : Vars' S → ℤ} (hz : label S L z) (i j : M S) :
    Jet (center p S.s z) (Q / 2) (X' (v S i j))
      (X' (u S i) * (X' (seed S S.b) * evalVec _ baseArgs j) +
        X' none ^ L * X' (seed S S.d) * X' (w S i j)) := by
  have h := jet_basePower p S.s z
  refine (h _).trans (Jet.symm ?_)
  rw [hz.2 i j, atom, Pi.smul_apply, smul_eq_mul, evalVec_prod, evalVec_prod]
  push_cast
  refine ((h _).mul ((h _).mul ?_)).add ((((h _).pow _).mul (h _)).mul (h _))
  exact Jet.prod fun _ _ => (h _).pow _

-- Hence the pairing with a short row accesses the base polynomial having those
-- coefficients, up to the auxiliary factors and a multiple of the prescribed factor.
private lemma jet_pair {L : ℕ} {z : Vars' S → ℤ} (hz : label S L z)
    (a : M S → ZMod p) (i : M S) :
    Jet (center p S.s z) (Q / 2) (pair S a (v S i))
      (X' none ^ L * X' (seed S S.d) * pair S a (w S i) +
        X' (u S i) * X' (seed S S.b) * aeval baseArgs (fromCoeffs a)) := by
  unfold pair
  rw [aeval_fromCoeffs, algebraMap_eq, dotProduct, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Jet.sum fun j _ => ((jet_entry S hz i j).mul_left _).trans (Jet.of_eq ?_)
  rw [mul_add, add_comm]
  congr 1
  · exact mul_left_comm ..
  · rw [← mul_assoc (X' _)]
    exact mul_left_comm ..

/-! ## Bringing in the seed jet properties -/

private def inc : WP S.τ S.s (ZMod p) →ₐ[ZMod p] R :=
  rename (Prod.map (seed S ∘ S.project) id)

private lemma inc_aeval (g : MvPolynomial S.τ (ZMod p)) :
    inc S (aeval (basePower p S.s) g) = aeval baseArgs g := by
  rw [comp_aeval_apply]
  simp only [inc, basePower, map_pow, rename_X]
  rfl

variable (h : Setup A D κ H c B K) (t : Target S B K)
variable (F : Finset (Vars' S → ℤ)) (f : WP S.τ S.s (ZMod p))
    (hf : SeedPolynomial A S.project (sizes H S.z₀) S.b S.d
      (F.image fun z => z ∘ seed S) f)
include h hf

local notation "b'" => seed S S.b
local notation "d'" => seed S S.d

private lemma import_jet (α : S.τ × Fin S.s →₀ ℕ)
    (hα : Finsupp.weight (wt p) α ≤ Q / 4) :
    ∃ Y Z : R, Deg (wt p) (B * Q) Y ∧ Deg (wt p) (B * Q) Z ∧
      Deg (scaledWt p (sizes H t.z)) ((sizes H t.z d' - 1 / B) * Q) Y ∧
      ∀ z ∈ F,
        Jet (center p S.s z) (Q / 2) (X' b' * inc S (invDeriv p α f)) Y ∧
        Jet (center p S.s z) (Q / 2) Y (X' d' * Z) := by
  obtain ⟨Y, Z, dY, dZ, low, jet⟩ := hf.2.2 α hα
  have advance := mul_le_mul_of_nonneg_right h.AB (Nat.cast_nonneg Q)
  refine ⟨rename (Prod.map (seed S) id) Y, rename (Prod.map (seed S) id) Z,
    (dY.mono advance).rename (fun _ => le_rfl), (dZ.mono advance).rename (fun _ => le_rfl),
    ?_, ?_⟩
  · rw [← t.old] at low
    exact (low.mono (mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (one_div_le_one_div_of_le h.Apos h.AB))
      (Nat.cast_nonneg _))).rename (fun _ => le_rfl)
  · intro z hz
    obtain ⟨j, k⟩ := jet _ (Finset.mem_image_of_mem _ hz)
    have j' := Charts.jet_rename (seed S) (z := center p S.s z) j
    have k' := Charts.jet_rename (seed S) (z := center p S.s z) k
    rw [map_mul, map_pow, rename_X, rename_rename] at j'
    rw [map_mul, map_pow, rename_X] at k'
    exact ⟨j', k'⟩

/-! ## Constructing the discrepancy -/

open scoped Classical in
private lemma discrepancy (hp : cut A < p)
    (det : ((mat S t.z).det : ZMod p) ≠ 0)
    (hF : ∀ z ∈ F, label S t.L z) :
    HasDiscrepancy p S.s B t.T H (.inl S.d) t.L t.z F := by
  -- Elimination
  obtain ⟨g, ng, dg, I, r, bounds, eqn⟩ := Elimination.identity A
    (le_trans (by norm_num) h.hA) S.τ S.cardτ S.s S.hs' p hp f hf.1
    (by rw [← lastWeight_cast]; exact hf.2.1)
  change aeval (basePower p S.s) g = _ at eqn
  rw [← lastWeight_cast] at bounds
  let a : M S → ZMod p := coeffVec _ g
  have ag : fromCoeffs a = g := fromCoeffs_coeffVec (Nat.le_floor dg)
  have na : a ≠ 0 := fun ha => ng (by rw [← ag, ha, map_zero])
  -- Pairing
  obtain ⟨i, hi⟩ := choose_row S t det a na
  let m (α : I) := X' (u S i) * inc S (r α)
  choose Y Z dY dZ low jet using fun α : I =>
    import_jet S h t F f hf α (bounds α α.property).1
  refine ⟨I, inferInstance, pair S a (v S i), pair S a (w S i), m, Y, Z,
    deg_pair S a _ h.oneB, deg_pair S a _ h.oneB, ?_, dY, dZ, short_pair S t a i,
    low, hi, ?_⟩
  · intro α
    have hr : Deg (wt p) (cut A * Q) (inc S (r α)) :=
      (bounds α α.property).2.rename fun _ => le_rfl
    refine ((deg_basePower _ _ _).mul hr).mono ?_
    rw [add_comm, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right h.cutB (Nat.cast_nonneg _)
  · intro z hz
    refine ⟨(jet_pair S (hF z hz) a i).trans ((Jet.refl _).add ?_),
      fun α => (jet α z hz).2⟩
    -- Use the elimination identity, then replace derivatives on jets.
    rw [ag, ← inc_aeval, eqn, ← Finset.sum_attach, map_sum, Finset.mul_sum]
    refine Jet.sum fun α _ => ?_
    rw [map_mul, mul_mul_mul_comm]
    exact (jet α z hz).1.mul_left _

end

/-- Augment the seed with short rows and a controlled jet discrepancy. -/
public theorem augment (h : Setup A D κ H c B K) (S : SeedData A D κ H c) :
    Nonempty (Augmented B K H) := by
  obtain ⟨t⟩ := target S h
  refine ⟨{
    s := S.s, hs := S.hs, hs' := S.hs'.trans h.AB, ι := Vars S, card := h.card_vars S
    label := label S t.L, z₀ := t.z, good := t.good, small := t.small, base := t.base
    d := .inl S.d, L := t.L, T := t.T, hT := t.hT, hT' := t.hT', value := t.value
    e := S.e, e_ne := S.e_ne
    e_le := S.e_le.trans (Real.exp_monotone (mul_le_mul_of_nonneg_right h.AB h.Hpos.le))
    lift := lift S h t
    jets := fun F hF => ?_ }⟩
  exact ((S.jets (F.image fun z => z ∘ seed S)
    (by simpa using fun z hz => (hF z hz).1)).and_eventually
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (cut A)).and (OAI.Algebra.eventually_intCast_ne_zero t.det))).mono
    fun p ⟨⟨hp, f, hf⟩, hc, hd⟩ => ⟨hp, discrepancy S h t F f hf hc hd hF⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
