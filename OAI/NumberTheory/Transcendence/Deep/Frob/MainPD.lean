module

public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# Principal PD ideals

A divided power structure on a principal ideal. It is determined by the divided powers
of the generator; all its axioms are polynomial identities (or existential polynomials)
in these. Thus it is stable under completely arbitrary base change. This is useful to extend
a PD ideal on a base to relative differential forms on any scheme, for Frobenius operations
in paper 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

/-- A generator of a principal ideal together with divided powers. -/
@[ext]
structure MainPD (A : Type*) [CommRing A] where
  π : A
  coeff : ℕ → A
  zero : coeff 0 = 1
  one : coeff 1 = π
  mem {n : ℕ} : n ≠ 0 → π ∣ coeff n
  mul (m n : ℕ) : coeff m * coeff n = Nat.choose (m + n) m * coeff (m + n)
  comp (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ a, coeff n = a * π ∧ a ^ m * coeff m = Nat.uniformBell m n * coeff (m * n)

namespace MainPD

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (P : MainPD A)

/-- PD ideal. -/
def ideal : Ideal A := Ideal.span {P.π}

lemma mem_iff {x : A} : x ∈ P.ideal ↔ P.π ∣ x := Ideal.mem_span_singleton

lemma mem_iff' {x : A} : x ∈ P.ideal ↔ ∃ a, x = a * P.π :=
  by simp only [P.mem_iff, dvd_def, mul_comm P.π]

lemma π_mem : P.π ∈ P.ideal := P.mem_iff.2 dvd_rfl

/-- Divided powers. -/
def pow (n : ℕ) (x : A) : A := by
  classical
  exact if hx : x ∈ P.ideal then (P.mem_iff'.mp hx).choose ^ n * P.coeff n else 0

lemma pow_mul (n : ℕ) (a : A) : P.pow n (a * P.π) = a ^ n * P.coeff n := by
  have ha := P.ideal.mul_mem_left a P.π_mem
  unfold pow
  rw [dite_eq_left ha]
  by_cases hn : n = 0
  · simp [hn]
  let b := (P.mem_iff'.mp ha).choose
  have hb : a * P.π = b * P.π := (P.mem_iff'.mp ha).choose_spec
  change b ^ n * _ = _
  obtain ⟨c, hc⟩ := P.mem hn
  rw [hc, ← mul_assoc, ← mul_assoc]
  congr 1
  clear hn hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ]
    rw [mul_assoc b, ih, mul_assoc, mul_left_comm b, ← hb]

def pd : DividedPowers P.ideal where
  dpow := P.pow
  dpow_null h := by unfold pow; rw [dite_eq_right h]
  dpow_zero h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.zero, pow_zero, one_mul]
  dpow_one h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.one, pow_one]
  dpow_mem hn h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul]
    exact P.ideal.mul_mem_left _ (P.mem_iff.mpr (P.mem hn))
  dpow_add hx hy := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, rfl⟩ := P.mem_iff'.mp hy
    rw [← add_mul, P.pow_mul, add_pow, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_assoc]
  dpow_mul h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, mul_assoc]
  mul_dpow h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul, ← pow_add, mul_left_comm]
  dpow_comp := by
    intro m n x hn hx
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, hb, h⟩ := P.comp m hn
    rw [P.pow_mul, hb, ← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, ← pow_mul',
      mul_assoc, h, mul_left_comm]

end MainPD
end OAI.NumberTheory.Transcendence.Deep
