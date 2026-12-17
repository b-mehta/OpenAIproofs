module
public import OAI.NumberTheory.ABC.Polar.Moments
import OAI.NumberTheory.ABC.Polar.Repeat
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Sign matrices

Sign-matrix existence of `polar:signs`, §5 (not including the
observation about choosing Q). We use the binary BCH construction as
in that proof (which cites Alon–Babai–Itai). Only even moments are needed:
the columns are signs indexed by `x` in a finite field of characteristic
two, corresponding to characters with frequencies `(x, x^3)`. Products
of four such columns sum to zero by character orthogonality and the
Sidon property, whenever one index occurs only once. This suffices for
the second and fourth moment conditions: in `Signs.criterion` we verify
by induction adding one column at a time, observing that the mixed
terms with an odd number of factors from that column sum to zero.
-/

namespace OAI.NumberTheory.ABC.Polar
namespace Signs

open Fintype

section Criterion

variable {I J : Type*} [Fintype I]

/-- A sufficient condition: vanishing of fourth mixed moments with
an index occurring just once. -/
theorem criterion (a : I → J → ℝ) (ha : ∀ i j, a i j ^ 2 = 1)
    (hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, a i r * a i j * a i k * a i l = 0)
    (v : J → ℝ) (s : Finset J) :
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 2 = card I * ∑ j ∈ s, v j ^ 2 ∧
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j ∈ s, v j ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    obtain ⟨x, hx⟩ : ∃ x : I → ℝ, ∀ i, ∑ j ∈ s, a i j * v j = x i := ⟨_, fun _ => rfl⟩
    simp only [Finset.sum_insert hr, hx] at ih ⊢
    have nr {j} (hj : j ∈ s) : r ≠ j := fun h ↦ hr (h.symm ▸ hj)
    have step (b : I → ℝ) : ∑ i, b i * x i = ∑ j ∈ s, (∑ i, b i * a i j) * v j := by
      simp [← hx, Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul, Finset.sum_comm]
    have sum_zero : ∑ i, a i r * x i = 0 := (step _).trans <| Finset.sum_eq_zero fun j hj ↦ by
      simpa [mul_assoc, ← sq, ha] using congrArg (· * v j) (hz r j j j (nr hj) (nr hj) (nr hj))
    have cube_zero : ∑ i, a i r * x i ^ 3 = 0 := by
      simp +contextual [pow_succ, ← mul_assoc, step, mul_right_comm _ (x _), hz, nr]
    refine ⟨?_, ?_⟩
    · have id i : (a i r * v r + x i) ^ 2 = v r ^ 2 + 2 * v r * (a i r * x i) + x i ^ 2 := by grind
      simp [id, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zero, ih.1, mul_add]
    · have id i : (a i r * v r + x i) ^ 4 = v r ^ 4 + 4 * v r ^ 3 * (a i r * x i) +
          6 * v r ^ 2 * x i ^ 2 + 4 * v r * (a i r * x i ^ 3) + x i ^ 4 := by grind
      simp [id, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zero, cube_zero, ih.1]
      linear_combination ih.2 + (by positivity : 0 ≤ 2 * (card I : ℝ) * v r ^ 4)

end Criterion

section BCH

variable {F : Type*} [Field F] [CharP F 2]

lemma sidon (a b c d : F) (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d)
    (hs : a + b + c + d = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ 0 := by
  have h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = (a + b) * (a + c) * (a + d) := by
    rw [← CharTwo.add_eq_zero.mp hs]
    clear hb hc hd hs
    grind only
  rw [h]
  exact mul_ne_zero (mul_ne_zero (CharTwo.add_eq_zero.not.mpr hb)
    (CharTwo.add_eq_zero.not.mpr hc)) (CharTwo.add_eq_zero.not.mpr hd)

/-- Use the additive character attached to the absolute trace.
Compare Mathlib `AddChar.FiniteField.primitiveChar`; here we
target ℤ and use trace surjectivity. -/
lemma exists_char [Finite F] : ∃ χ : AddChar F ℤ, χ.IsPrimitive := by
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let ψ := AddChar.zmodChar 2 (show (-1 : ℤ) ^ 2 = 1 by norm_num)
  let f := Algebra.trace (ZMod 2) F
  refine ⟨ψ.compAddMonoidHom f.toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ?_)⟩
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨x, ?_⟩
  change ψ ((Algebra.trace (ZMod 2) F) x) ≠ 1
  rw [hx]
  rw [AddChar.zmodChar_apply]
  decide

lemma bch [Fintype F] {J : Type*} [Fintype J] (x : J ↪ F) :
    ∃ A : F × F → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A := by
  classical
  obtain ⟨χ, hχ⟩ := exists_char (F := F)
  let A (i : F × F) (j : J) := χ (i.1 * x j + i.2 * x j ^ 3)
  have hsq i j : A i j ^ 2 = 1 := by simp [A, ← AddChar.map_nsmul_eq_pow, CharTwo.two_eq_zero]
  have hcrit := criterion (fun i j ↦ (A i j : ℝ)) (fun i j ↦ by exact_mod_cast hsq i j)
  refine (fun hz ↦ ⟨A, fun i j ↦ (abs_pow_eq_one _ two_ne_zero).mp (by simp [hsq]),
    fun v ↦ (hcrit hz v _).1, fun v ↦ (hcrit hz v _).2⟩) fun r j k l hj hk hl ↦ ?_
  norm_cast
  have hprod (i : F × F) : A i r * A i j * A i k * A i l =
      χ (i.1 * (x r + x j + x k + x l)) * χ (i.2 * (x r ^ 3 + x j ^ 3 + x k ^ 3 + x l ^ 3)) := by
    simp only [A, ← AddChar.map_add_eq_mul]
    ring_nf
  simp_rw [hprod, sum_prod_type, ← Fintype.sum_mul_sum, AddChar.sum_mulShift _ hχ]
  simpa using mt (sidon _ _ _ _ (x.injective.ne hj) (x.injective.ne hk) (x.injective.ne hl))

end BCH
end Signs

open Fintype

/-- Sign matrices with controlled second and fourth moments. -/
public theorem signs : SignsStatement := by
  rintro Q hQ ⟨b, rfl⟩ J _ n hJ ⟨t, ht⟩
  let F := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite _
  have hF : card F = 2 ^ b := card_eq_nat_card.trans
    (GaloisField.card 2 b (by rintro rfl; simp at hQ))
  obtain ⟨x⟩ : Nonempty (J ↪ F) :=
    Function.Embedding.nonempty_of_card_le (hJ.trans_eq hF.symm)
  obtain ⟨A, ha, hm⟩ := Signs.bch x
  let e : Fin n ≃ Fin t × F × F := Fintype.equivOfCardEq (by
    simp only [card_prod, Fintype.card_fin, ht, hF]
    ring)
  exact ⟨fun i ↦ A (e i).2, fun _ _ ↦ ha _ _, hm.replicate.reindex e⟩

end OAI.NumberTheory.ABC.Polar
