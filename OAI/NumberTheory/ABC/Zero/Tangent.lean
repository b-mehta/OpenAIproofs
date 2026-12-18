module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Basic
public import OAI.NumberTheory.ABC.Witt.Translate
import OAI.NumberTheory.ABC.Witt.Basic
import OAI.NumberTheory.ABC.Zero.Difference

section
-- merged from OAI.NumberTheory.ABC.Zero.Root

/-!
# p-th powers from a frame of derivations

Purely algebraic input for the Frobenius root step (§3 high-index projection).
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Zero

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
local notation "R" => MvPolynomial σ K

/-- Criterion for a polynomial to be a p-th power. -/
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : R) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply RingHom.mem_range (f := frobenius R p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => AddMonoidAlgebra.coeff q (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩

/-- Over a perfect field of positive characteristic, a polynomial killed
by derivations framing the tangent space at zero is a p-th power. -/
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K R R)
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : R) (h : ∀ i : σ, D i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : R) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

end OAI.NumberTheory.ABC.Zero
end

end

/-!
# Invariant tangent derivations

For the §3 projection lemma. The key identity is that iterating a
tangent vector field `p` times gives the tangent vector field in the
next slot. We derive this from the formula for multiplication by `p`,
using forward differences.
-/

public section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

variable (p) in
/-- Tangent derivation in one slot. -/
@[expose] def D (i : σ) (k : Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i, k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul, Finsupp.antidiagonal_single]
    rw [show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
    simp [mul_comm])

variable (p) in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl

variable (p) in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f

section
variable [DecidableEq σ]

private def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0

omit [Fact p.Prime] in
private lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl

private lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  ext j m
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]

/-- Expansion of a translation in a single slot.
We preimage a suitable superset of the increment support under `Finsupp.single`. -/
private lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]

end

variable (p) [CharP R p]

/-- Iterating `p` times advances by one slot. -/
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  -- Evaluate at generic point, allowing a formal indeterminate for the increment.
  let A := WP σ s R
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h

variable [NeZero s]

theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl

/-- The base tangent derivations suffice to detect p-th powers. -/
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, coeff_X, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _

end OAI.NumberTheory.ABC.Zero
