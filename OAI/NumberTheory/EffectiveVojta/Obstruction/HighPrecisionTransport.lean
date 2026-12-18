module

public import OAI.NumberTheory.ABC.Transport.HermiteMatrix
public import OAI.NumberTheory.ABC.Transport.Core
import OAI.NumberTheory.ABC.Transport.Matrix
import Mathlib.Data.ZMod.Units
public import OAI.NumberTheory.ABC.Transport.Defs
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

section
-- merged from OAI.NumberTheory.EffectiveVojta.Obstruction.ShiftCongruences

/-!
# Hermite shift matrices modulo a prime power

Taylor expansion compares the shifted jet samples with those at a
congruent shift. Modulo `ℓ^b` the output correction factor only mixes
rows at the same node, except possibly in the last `b` rows at each node.

The integral Hermite matrices include a change of basis local to each
node. The matrix at shift zero is triangular there. This yields a
correction to the identity as well as to any congruent target shift.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

open Polynomial Matrix OAI.NumberTheory.ABC.Transport Hermite

variable {R : Type*} [CommRing R] {m ν b : ℕ}

/-- Node-local except possibly in last orders. -/
@[expose] public def Banded (b : ℕ) (A : Matrix (Slot m ν) (Slot m ν) R) : Prop :=
  ∀ i j, i.2.val + b ≤ ν → i.1 ≠ j.1 → A i j = 0

/-- A vanishing jet persists (up to the last `b` orders) under nilpotent shift. -/
private theorem vanish {f : R[X]} (hf : ∀ n < ν, f.coeff n = 0)
    {u : R} (hu : u ^ b = 0) {h : ℕ} (hh : h + b ≤ ν) :
    (taylor u f).coeff h = 0 := by
  rw [taylor_coeff, eval_eq_sum_range]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k b with hk|hk
  · rw [hasseDeriv_coeff, hf _ (by omega), mul_zero, zero_mul]
  · rw [pow_eq_zero_of_le hk hu, mul_zero]

/-- Changing shift amounts to a banded output factor. Indeed on multiplying by
a column of the old inverse, interpret the two products as the two sets of
samples of some polynomial. Apply the vanishing observation off-node. -/
private theorem change_shift {t₀ t : R} (hu : (t₀ - t) ^ b = 0)
    {B : Matrix (Slot m ν) (Slot m ν) R} (inv : matrix t * B = 1) :
    Banded b (matrix t₀ * B) := by
  intro i j early off
  let f := ∑ k, B k j • fundamental R k
  have eval (x : R) (k : Slot m ν) :
      sample x f k = (matrix (m := m) (ν := ν) x * B) k j := by
    simp only [f, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_apply, matrix, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← eval, sample_apply, show t₀ + ↑i.1.val = t₀ - t + (t + ↑i.1.val) by abel,
    ← taylor_taylor]
  refine vanish (fun n hn => ?_) hu early
  change sample t f (i.1, (⟨n, hn⟩ : Fin ν)) = 0
  rw [eval, inv, one_apply_ne]
  intro e
  have e' := congrArg Prod.fst e
  exact off e'

private theorem mul_zero_shift {B : Matrix (Slot m ν) (Slot m ν) R} (h : Banded b B) :
    Banded b (matrix (0 : R) * B) := by
  intro i j early off
  rw [Matrix.mul_apply]
  -- Triangularity of the zero-shift Hermite matrix.
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [matrix, of_apply]
  by_cases eq : i.1 = k.1
  · rcases le_or_gt k.2.val i.2.val with hk|hk
    · rw [h k j (by omega) (eq ▸ off), mul_zero]
    · rw [sample_apply, zero_add, eq, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right hk.not_ge, zero_mul]
  · rw [fundamental_off i k eq, zero_mul]

/-- Multiplication by the inverse zero-shift matrix also respects the band,
by finiteness. -/
private theorem of_zero_shift [Finite R] {B : Matrix (Slot m ν) (Slot m ν) R}
    (unit : IsUnit (matrix (m := m) (ν := ν) (0 : R)))
    (h : Banded b (matrix (0 : R) * B)) :
    Banded b B := by
  let S := {A : Matrix (Slot m ν) (Slot m ν) R // Banded b A}
  let f : S → S := fun A => ⟨_, mul_zero_shift A.property⟩
  have hinj : Function.Injective f :=
    fun _ _ eq => Subtype.ext (unit.mul_right_inj.mp (congrArg Subtype.val eq))
  obtain ⟨A, hA⟩ := Finite.surjective_of_injective hinj ⟨_, h⟩
  have eq : A.val = B := unit.mul_right_inj.mp (congrArg Subtype.val hA)
  exact eq ▸ A.property

variable {ℓ : ℕ}

private theorem red_matrix (d : ℕ) (t : ℤ) :
    red d (matrix (m := m) (ν := ν) t) = matrix (t : ZMod d) :=
  matrix_map t _

/-- Invertibility modulo `ℓ` implies invertibility modulo `ℓ^b`. -/
private theorem unit_matrix (hp : ℓ.Prime) (hm : m ≤ ℓ) (t : ℤ) :
    IsUnit (red (ℓ^b) (matrix (m := m) (ν := ν) t)) := by
  have iff (d : ℕ) :
      IsUnit (red d (matrix (m := m) (ν := ν) t)) ↔
      IsCoprime (d : ℤ) (matrix (m := m) (ν := ν) t).det := by
    rw [Matrix.isUnit_iff_isUnit_det, ← ZMod.coe_int_isUnit_iff_isCoprime]
    apply iff_of_eq
    apply congrArg IsUnit
    exact ((Int.castRingHom (ZMod d)).map_det _).symm
  let : Fact ℓ.Prime := ⟨hp⟩
  rw [iff, Nat.cast_pow]
  apply IsCoprime.pow_left
  rw [← iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, red_matrix]
  apply Hermite.det_ne_zero
  -- Distinct nodes stay distinct modulo the simulation prime.
  intro i j e
  have e' := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hm),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hm)] at e'
  exact Fin.ext e'

/-- Changing shift (or correcting to identity), as a banded output factor. -/
public theorem factor (hp : ℓ.Prime) (hm : m ≤ ℓ) (b : ℕ) {t₀ t : ℤ}
    (ht : (ℓ : ℤ) ∣ t₀ - t) {R₀ : Matrix (Slot m ν) (Slot m ν) ℤ}
    (target : R₀ = matrix t₀ ∨ t₀ = 0 ∧ R₀ = 1) :
    ∃ A, IsUnit A ∧ Banded b A ∧ A * red (ℓ^b) (matrix t) = red (ℓ^b) R₀ := by
  have hu : ((t₀ : ZMod (ℓ^b)) - t)^b = 0 := by
    rw [← Int.cast_sub, ← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact pow_dvd_pow_of_dvd ht b
  have unit := unit_matrix (ν := ν) (b := b) hp hm
  let B := (unit t).unit⁻¹
  have inv : B.val * red (ℓ^b) (matrix t) = 1 := (unit t).val_inv_mul
  have band : Banded b (red (ℓ^b) (matrix t₀) * B.val) := by
    rw [red_matrix]
    apply change_shift hu
    rw [← red_matrix]
    exact (unit t).mul_val_inv
  rcases target with rfl | ⟨rfl,rfl⟩
  · exact ⟨_, (unit t₀).mul B.isUnit, band, by rw [mul_assoc, inv, mul_one]⟩
  · refine ⟨_, B.isUnit, ?_, inv.trans (red_one _).symm⟩
    let : NeZero (ℓ^b) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have h := unit 0
    rw [red_matrix, Int.cast_zero] at h band
    exact of_zero_shift h band

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

end

/-!
# Leakage and height after high precision correction

Lift the correction factor of `ShiftCongruences` entrywise to integers.
Except possibly in the last rows at a node, its support is local to
that node. Counting the exceptional rows bounds the leakage. Choosing
least residues bounds the logarithmic height of the matrix.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

open ABC.Transport Hermite ABC.Decoder Transcendence.MatrixApprox Matrix Real

variable {m ν b : ℕ}

private theorem count (m ν b : ℕ) (V : Type) [Fintype V] :
    Fintype.card {i : Slot m ν × V // ν < i.1.2.val + b} ≤ m * b * Fintype.card V := by
  let f (i : {i : Slot m ν × V // ν < i.1.2.val + b}) : Slot m b × V :=
    ((i.val.1.1, ⟨ν - i.val.1.2.val, by have := i.property; omega⟩), i.val.2)
  have hf : Function.Injective f := by
    intro i j e
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    exact Subtype.ext (Prod.ext (Prod.ext e.1.1 (Fin.ext (by omega))) e.2)
  simpa only [Slot, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

variable {G : Type} {D : ℝ}

/-- Leakage of a banded lift (at an arbitrary packet prime). -/
private theorem leaks (hν : 0 < ν) {p : ℕ} [Fact p.Prime] {P : Packet G p}
    (dim : (Fintype.card P.V : ℝ) ≤ D * Fintype.card P.B)
    (y : Fin m → G) {B : Matrix (Slot m ν) (Slot m ν) ℤ} (band : Banded b B) :
    Leaks P (fun j => y j.1) (fun j => y j.1) B (D * b / ν) := by
  refine (LowRank.of_rows (fun i => ν < i.1.2.val + b) ?_).mono ?_
  · rintro ⟨i,v⟩ ⟨j,w⟩ h
    rw [discrepancy_apply]
    simp only [Function.comp_apply]
    by_cases e : i.1 = j.1
    · rw [e, sub_self, mul_zero]
    · rw [red_apply, band i j (le_of_not_gt h) e, Int.cast_zero, zero_mul]
  · calc
      _ ≤ (m : ℝ) * b * Fintype.card P.V := by exact_mod_cast count m ν b P.V
      _ ≤ (m : ℝ) * b * (D * Fintype.card P.B) :=
        mul_le_mul_of_nonneg_left dim (by positivity)
      _ = _ := by
        simp only [Slot, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp

variable [Mul G] {W : PacketSys G} {ℓ : ℕ}

/-- Correct an integral Hermite transport to simulate another, or the identity.
`D` bounds the packet dimension ratio (ambient/detected). -/
public theorem correct (hm : 0 < m) (hν : 0 < ν) (hb : 0 < b) (hp : ℓ.Prime)
    (large : m ≤ ℓ)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (W p).V : ℝ) ≤ D * Fintype.card (W p).B)
    {x : Slot m ν → G} (y : Fin m → G) {t₀ t : ℤ} {h l : ℝ}
    (ordinary : Good W x (fun j => y j.1) (matrix t) h l)
    (ht : (ℓ : ℤ) ∣ t₀ - t) {R₀ : Matrix (Slot m ν) (Slot m ν) ℤ}
    (target : R₀ = matrix t₀ ∨ t₀ = 0 ∧ R₀ = 1) :
    ∃ R, Good W x (fun j => y j.1) R (h + (log m + log ν + b * log ℓ)) (l + D * b / ν) ∧
      red (ℓ^b) R = red (ℓ^b) R₀ := by
  obtain ⟨A, unit, band, eq⟩ := factor hp large b ht target
  have hℓ := hp.pos
  let : Fact (1 < ℓ^b) := ⟨one_lt_pow₀ hp.one_lt hb.ne'⟩
  let : NeZero (ℓ^b) := ⟨by positivity⟩
  let B : Matrix (Slot m ν) (Slot m ν) ℤ := .of fun i j => ↑(A i j).val
  have redB : red (ℓ^b) B = A := by
    ext
    simp only [red_apply, B, of_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have bandB : Banded b B := by
    intro i j h off
    simp [B, band i j h off]
  refine ⟨B * matrix t, ordinary.trans ?_, by rw [red_mul, redB, eq]⟩
  apply Good.mk'
  · intro z
    rw [← redB, Matrix.isUnit_iff_isUnit_det] at unit
    apply unit.ne_zero
    have map : (red (ℓ^b) B).det = (Int.castRingHom (ZMod (ℓ^b))) B.det :=
      ((Int.castRingHom (ZMod (ℓ^b))).map_det B).symm
    rw [map, z, map_zero]
  · intro i
    have small (j) : |(B i j : ℝ)| ≤ (ℓ : ℝ)^b := by
      simp only [B, of_apply, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (A i j).val_lt.le
    refine (Finset.sum_le_sum (fun j _ => small j)).trans ?_
    rw [exp_add, exp_add, exp_nat_mul, exp_log (by positivity), exp_log (by positivity),
      exp_log (by positivity)]
    simp [Slot]
  · exact Filter.Eventually.of_forall fun p _ g => leaks hν (dim p) (fun i => g * y i) bandB

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision
