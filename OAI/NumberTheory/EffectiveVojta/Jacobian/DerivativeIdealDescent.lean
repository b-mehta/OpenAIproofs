module

public import OAI.NumberTheory.ABC.Witt.Translate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Witt.Determinant
import Mathlib.RingTheory.MvPolynomial.Expand
public import OAI.NumberTheory.ABC.Zero.Statement
import all OAI.NumberTheory.ABC.Zero.Eliminate
import OAI.NumberTheory.ABC.Zero.Main
import OAI.NumberTheory.ABC.Zero.Wronskian

section
-- merged from OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealFiltration

/-!
# Filtration by certified membership in a derivative ideal

Fix a polynomial `F` and generate an ideal by selected invariant derivatives
of `F`. At degree bound `d`, index `r` and Frobenius power `q`, we require
that for every multi-index `m` of weight below `r`, the polynomial
`(invDeriv p m f) ^ q` belong to the ideal with multiplier degrees at most `q * d`.

Certificates compose under products and determinants. Differentiation lowers
the index by the derivative weight, and taking a Frobenius root replaces
`q` by `p * q`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {F f g : WP σ s K} {d d' r r' : ℝ} {e : ℕ}

variable (p) in
/-- Indices of the nonzero derivatives generating the ideal. -/
@[expose] public def derivativeIndices (F : WP σ s K) : Finset (σ × Fin s →₀ ℕ) :=
  (invSupport p F).filter fun m => Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) / 4

variable (p) in
/-- Ideal membership with a multiplier degree bound. -/
@[expose] public def IdealRep (F : WP σ s K) (d : ℝ) (g : WP σ s K) : Prop :=
  ∃ R : (σ × Fin s →₀ ℕ) → WP σ s K,
    (∀ m, Deg (wt p) d (R m)) ∧ g = ∑ m ∈ derivativeIndices p F, R m * invDeriv p m F

variable (p) in
/-- The invariant. Here `q = p ^ e`, and derivative means invariant
derivative (translation in Witt addition and extracting a coefficient
in the increment). -/
public structure DerivativeCertificate (F : WP σ s K) (e : ℕ) (d r : ℝ) (f : WP σ s K) : Prop where
  /-- Degree bound. -/
  deg : Deg (wt p) d f
  /-- Index bound via certificates of ideal membership, with controlled
  degrees of the multipliers. -/
  rep : ∀ m, Finsupp.weight (wt p) m < r →
    IdealRep p F ((p : ℝ) ^ e * d) (invDeriv p m f ^ p ^ e)

namespace IdealRep

private theorem zero : IdealRep p F d 0 :=
  ⟨fun _ => 0, fun _ => Deg.zero, by simp⟩

private theorem mono (hg : IdealRep p F d g) (hd : d ≤ d') : IdealRep p F d' g := by
  obtain ⟨R, hR, eq⟩ := hg
  exact ⟨R, fun m => (hR m).mono hd, eq⟩

private theorem sum {ι : Type*} {t : Finset ι} {a : ι → WP σ s K}
    (ha : ∀ i ∈ t, IdealRep p F d (a i)) :
    IdealRep p F d (∑ i ∈ t, a i) := by
  choose! R hdeg heq using ha
  refine ⟨fun m => ∑ i ∈ t, R i m, fun m => Deg.sum fun i hi => hdeg i hi m, ?_⟩
  rw [Finset.sum_congr rfl heq, Finset.sum_comm]
  simp_rw [Finset.sum_mul]

private theorem mul (hf : IdealRep p F d f) (hg : Deg (wt p) d' g) :
    IdealRep p F (d + d') (f * g) := by
  obtain ⟨R, hdeg, heq⟩ := hf
  refine ⟨fun m => R m * g, fun m => (hdeg m).mul hg, ?_⟩
  rw [heq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem C_mul (hf : IdealRep p F d f) (c : K) :
    IdealRep p F d (C c * f) := by
  rw [mul_comm]
  simpa only [add_zero] using hf.mul (g := C c) (Deg.C le_rfl)

end IdealRep

namespace DerivativeCertificate

/-- Starting point for the invariant. -/
public theorem initial (hd : 0 ≤ d) (hF : Deg (wt p) d F) :
    DerivativeCertificate p F 0 d ((p : ℝ) ^ (s - 1) / 4) F := by
  classical
  refine ⟨hF, fun m hm => ?_⟩
  rw [pow_zero, one_mul, pow_zero, pow_one]
  by_cases h : invDeriv p m F = 0
  · rw [h]
    exact IdealRep.zero
  have hm' : m ∈ derivativeIndices p F := Finset.mem_filter.mpr ⟨mem_invSupport_iff.mpr h, hm.le⟩
  refine ⟨fun n => if n = m then 1 else 0, fun n => ?_, by simp [ite_mul, hm']⟩
  dsimp only
  split
  · exact Deg.one hd
  · exact Deg.zero

/-- Weakening both bounds. -/
public theorem mono (hf : DerivativeCertificate p F e d r f) (hd : d ≤ d') (hr : r' ≤ r) :
    DerivativeCertificate p F e d' r' f :=
  ⟨hf.deg.mono hd, fun m hm => (hf.rep m (hm.trans_le hr)).mono (by gcongr)⟩

private theorem index_zero (hf : Deg (wt p) d f) :
    DerivativeCertificate p F e d 0 f :=
  ⟨hf, fun m hm => ((weight_nonneg (wt_nonneg p) m).not_gt hm).elim⟩

private theorem deg_deriv (hf : DerivativeCertificate p F e d r f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) d (invDeriv p m f) :=
  (hf.deg.invDeriv m).mono (sub_le_self _ (weight_nonneg (wt_nonneg p) _))

/-! ## Products and determinants -/

variable [CharP K p]

private theorem mul (hf : DerivativeCertificate p F e d r f) (hg : DerivativeCertificate p F e d' r' g) :
    DerivativeCertificate p F e (d + d') (r + r') (f * g) := by
  classical
  refine ⟨hf.deg.mul hg.deg, fun m hm => ?_⟩
  rw [mul_add, invDeriv_mul, sum_pow_char_pow]
  apply IdealRep.sum
  rintro ⟨i, j⟩ hij
  have hij' : i + j = m := Finset.mem_antidiagonal.mp hij
  rw [← hij', map_add] at hm
  rw [mul_pow]
  -- One of the factors has certified ideal membership.
  rcases lt_or_ge (Finsupp.weight (wt p) i) r with hi | hi
  · exact (hf.rep i hi).mul (by simpa only [Nat.cast_pow] using (hg.deg_deriv j).pow (p ^ e))
  · rw [mul_comm (invDeriv _ _ f ^ _), add_comm]
    exact (hg.rep j (by linarith only [hm, hi])).mul
      (by simpa only [Nat.cast_pow] using (hf.deg_deriv i).pow (p ^ e))

private theorem sum {ι : Type*} {t : Finset ι} {a : ι → WP σ s K}
    (ha : ∀ i ∈ t, DerivativeCertificate p F e d r (a i)) :
    DerivativeCertificate p F e d r (∑ i ∈ t, a i) := by
  refine ⟨Deg.sum (fun i hi => (ha i hi).deg), fun m hm => ?_⟩
  rw [map_sum, sum_pow_char_pow]
  exact IdealRep.sum fun i hi => (ha i hi).rep m hm

private theorem prod {ι : Type*} {t : Finset ι} {a : ι → WP σ s K} {d r : ι → ℝ}
    (ha : ∀ i ∈ t, DerivativeCertificate p F e (d i) (r i) (a i)) :
    DerivativeCertificate p F e (∑ i ∈ t, d i) (∑ i ∈ t, r i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Finset.sum_empty]
    exact index_zero (Deg.one le_rfl)
  | @insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.sum_insert hit, Finset.sum_insert hit]
    exact (ha i (by simp)).mul (ih fun j hj => ha j (by simp [hj]))

/-- Powers scale the degree and index bounds. -/
public theorem pow (hf : DerivativeCertificate p F e d r f) (n : ℕ) :
    DerivativeCertificate p F e (n * d) (n * r) (f ^ n) := by
  simpa [nsmul_eq_mul] using prod (t := Finset.range n) (fun _ _ => hf)

/-- In a determinant of bounded-degree entries, certification on a single
column is sufficient to carry over to the output at the same index. -/
public theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (WP σ s K)}
    (hdeg : ∀ i j, Deg (wt p) d (M i j))
    (j₀ : ι) (hcert : ∀ i, DerivativeCertificate p F e d r (M i j₀)) :
    DerivativeCertificate p F e (Fintype.card ι * d) r M.det := by
  rw [Matrix.det_apply']
  apply sum
  intro τ _
  have sign (n : ℤ) : DerivativeCertificate p F e 0 0 (n : WP σ s K) :=
    index_zero (by simpa using Deg.C (w := wt p) (r := (n : K)) (d := 0) le_rfl)
  have col (j : ι) : DerivativeCertificate p F e d (if j = j₀ then r else 0) (M (τ j) j) := by
    split
    · subst j; exact hcert _
    · exact index_zero (hdeg _ _)
  simpa [nsmul_eq_mul] using (sign τ.sign).mul (prod (t := Finset.univ) fun j _ => col j)

/-! ## Differentiation and root -/

omit [CharP K p] in
/-- Composing invariant derivatives gives a linear combination of them.
To see this on the `k`-th coefficient, move the coefficient to the inside
by commutation and use linearity. -/
private theorem compose (m n : σ × Fin s →₀ ℕ) :
    invDeriv p m (invDeriv p n f) =
      ∑ t ∈ invSupport p f,
        coeff m (invDeriv p n (monomial t (1 : K))) • invDeriv p t f := by
  classical
  ext k
  change coeff k _ = coeff k _
  rw [coeff_invDeriv_comm, invDeriv_comm]
  have expand : invDeriv p k f = ∑ t ∈ invSupport p f,
      coeff k (invDeriv p t f) • monomial t (1 : K) := by
    ext t
    change coeff t _ = coeff t _
    rw [coeff_invDeriv_comm, coeff_sum_apply]
    by_cases h : invDeriv p t f = 0 <;> simp [mul_ite, h]
  rw [expand, map_sum, coeff_sum_apply, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, coeff_smul_apply, coeff_smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Differentiation lowers the index while preserving the bound on multiplier degrees. -/
public theorem derivative (hf : DerivativeCertificate p F e d r f) (n : σ × Fin s →₀ ℕ) :
    DerivativeCertificate p F e d (r - Finsupp.weight (wt p) n) (invDeriv p n f) := by
  refine ⟨hf.deg_deriv n, fun m hm => ?_⟩
  rw [compose, sum_pow_char_pow]
  refine IdealRep.sum fun t _ => ?_
  by_cases h : Finsupp.weight (wt p) t < r
  · rw [Algebra.smul_def, mul_pow, ← map_pow, algebraMap_eq]
    exact (hf.rep t h).C_mul _
  · -- The coefficient vanishes when the index is too large.
    have hz : coeff m (invDeriv p n (monomial t (1 : K))) = 0 :=
      ((Low.monomial (not_lt.mp h)).invDeriv n).coeff_eq_zero hm
    rw [hz, zero_smul,
      zero_pow (pow_ne_zero e (Fact.out (p := p.Prime)).ne_zero)]
    exact IdealRep.zero

private theorem frobenius_derivative (m : σ × Fin s →₀ ℕ) :
    invDeriv p (p • m) (f ^ p) = invDeriv p m f ^ p := by
  rw [invDeriv_apply, invDeriv_apply, map_pow, map_pow, ← map_frobenius_expand,
    coeff_map_apply, frobenius_def]
  congr 1
  exact coeff_expand_smul _ (Fact.out (p := p.Prime)).ne_zero _ _

/-- Taking a p-th root. Divide the bounds by `p`, while changing the
certified power from `p ^ e` to `p ^ (e + 1)`. -/
public theorem root (hf : DerivativeCertificate p F e (p * d) (p * r) (f ^ p)) :
    DerivativeCertificate p F (e + 1) d r f := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine ⟨hf.deg.of_frobenius, fun m hm => ?_⟩
  rw [pow_succ, mul_assoc, pow_succ', pow_mul, ← frobenius_derivative]
  apply hf.rep
  rw [map_nsmul, nsmul_eq_mul]
  gcongr

end DerivativeCertificate
end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end

end

/-!
# Descent for the derivative ideal

The high-index projection argument from `OAI.NumberTheory.ABC.Zero` carries
through with certificates of ideal membership. For a determinant it suffices
to impose the index condition on one column.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero hiding eliminate eliminate_set eliminate_all kill_base descend project

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p]
variable {F f : WP σ s K} {e a : ℕ} {d r : ℝ} {k l : Fin s}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

private theorem DerivativeCertificate.tangent (hf : DerivativeCertificate p F e d r f)
    (i : σ) (k : Fin s) (n : ℕ) :
    DerivativeCertificate p F e d (r - n * P[k]) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single, wt] using ih.derivative (Finsupp.single (i, k) 1)

/-- Kill one tangent component in slot k by forming a Wronskian with
respect to its p-th root in slot k-1. -/
private theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) r f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump a * P[k]) (r - a * P[l]) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf₀ (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, hne', ?_, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * P[k]) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    -- In column zero, only the lower derivatives reduce the index.
    have col (x : Fin (n + 1)) : DerivativeCertificate p F e (a * P[k]) (r - a * P[l]) (M x 0) :=
      (hf.tangent i l x.val).mono le_rfl (by gcongr; omega)
    refine (DerivativeCertificate.det hM 0 col).mono ?_ le_rfl
    rw [Fintype.card_fin, jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) r f) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump^[t.card] a * P[k]) (r - jump^[t.card] a * P[l]) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf₀, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, hkill⟩ := ih
    obtain ⟨q, hq₀, hq, hqi, hpres⟩ := eliminate hkl i hg₀ hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq₀, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

local notation "b" => Fintype.card σ

/-- Eliminate all and take a power to build in some room for
further losses of index. -/
private theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) P[k] f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (rise b a * P[k]) ((b + 1 : ℝ) * P[k]) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_set hkl hf₀ hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, pow_ne_zero _ hq₀, (hq.pow (2 * (b + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (P[k]), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise b a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]

variable [NeZero s]

/-- Kill the base derivations by taking cheap further derivatives.
The top kills ensure nilpotency with exponent at most `p ^ k`. -/
private theorem kill_base (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e d r f)
    (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e d (r - t.card * P[k]) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf₀, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg₀ he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, (hg.tangent i 0 n).mono le_rfl ?_, fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

variable [PerfectRing K p] [Fintype σ]

/-- The level descent. -/
private theorem descend (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) P[k] f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F (e + 1) (rise b a * P[l]) P[l] g := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_all hkl ha hf₀ hf
  obtain ⟨u, hu₀, hu, _, hbase⟩ := kill_base hq₀ hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  have hp := (Fact.out (p := p.Prime)).ne_zero
  exact ⟨g, (pow_ne_zero_iff hp).mp hu₀, hu.root⟩

/-- Iterate to level zero, where the degree bound puts the polynomial
on the base slots alone. Twisting the coefficients by Frobenius then gives
a representation in the ideal after substitution of the corresponding
powers of the base slots.

Here we descend from level `k` having already taken `e` roots. -/
public theorem project (k a : ℕ) (hk : k < s) (he : e + k = s - 1)
    (ha : (rise b)^[k] a < p)
    (hf₀ : f ≠ 0)
    (hf : DerivativeCertificate p F e (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ (rise b)^[k] a ∧
      IdealRep p F ((p : ℝ) ^ (s - 1) * (rise b)^[k] a)
        (aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g) := by
  induction k generalizing a e f with
  | zero =>
    rw [Nat.add_zero] at he
    subst e
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    have hg : g ≠ 0 := fun h => hf₀ (by rw [h, map_zero])
    refine ⟨map (iterateFrobenius K p (s - 1)) g, ?_, (deg_one_nat_iff _).mp (hd.map _), ?_⟩
    · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))).mpr hg
    · have repr := hf.rep 0 (by simp)
      rw [invDeriv_zero, ← iterateFrobenius_def, rename_eq_aeval, map_aeval] at repr
      rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, RingHom.iterateFrobenius_comm]
      exact repr
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq₀, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf₀ hf
    exact ih _ (by omega) (by omega) ha hq₀ hq

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
