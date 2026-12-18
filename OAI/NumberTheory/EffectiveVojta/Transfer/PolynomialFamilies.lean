module

import all OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
public import OAI.NumberTheory.EffectiveVojta.Transfer.Determinant
public import OAI.NumberTheory.EffectiveVojta.Transfer.StandardNumberField
public import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
import all OAI.NumberTheory.Vojta.Geometry.Boundary.AuxiliaryCoordinates
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import Mathlib.Analysis.Real.Cardinality
import all OAI.NumberTheory.Vojta.Geometry.Boundary.IntegralBound
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
public import OAI.NumberTheory.EffectiveVojta.Transfer.JetTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic
public import OAI.NumberTheory.EffectiveVojta.Transfer.TupleEncoding
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields
public import OAI.NumberTheory.EffectiveVojta.Transfer.FinitePlaceCost

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.AuxiliaryIntegers

/-!
# Integer auxiliaries over the rationals

Some standard estimates we'll transfer, in particular rounding in the value group
at primes.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open OAI.NumberTheory.Transcendence.Arith Real OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

private theorem step_eq (v : FinPlace ℚ) : OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (.fin v) = step v := by
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  change OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v.place = _
  rw [OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_fin, he, Nat.cast_one, div_one]
  rfl

/-- Given mass `f` to truncate and integer `N > 0`: choose one integer `r` with prescribed
orders at all primes. At each prime, shifts by powers of `r` in [-N,N] reduce any log
bounded by `f` to size at most `f/N`. The finite log of `r` itself also costs at most
`f/N`, apart from one step. -/
theorem rounding (f : RealWorld.Cost ℚ) (hf : ∀ v, 0 ≤ f v) (N : ℤ) (hN : 0 < N) :
    ∃ r : ℚ, r ≠ 0 ∧ height r ≤ RealWorld.mean f ∧
      ∀ v : Place ℚ, ¬ v.IsInf →
        |logv v r| ≤ f v ∧ |logv v r| ≤ OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v + f v / N ∧
        ∀ y, |logv v y| ≤ f v → ∃ n : ℤ, -N ≤ n ∧ n ≤ N ∧
          |logv v y + n * logv v r| ≤ f v / N := by
  let m (v : FinPlace ℚ) := ⌊f (.fin v) / step v⌋
  let k (v : FinPlace ℚ) := ⌈(m v : ℝ) / N⌉
  have hm v : (0 : ℝ) ≤ m v := mod_cast Int.floor_nonneg.mpr (div_nonneg (hf _) (step_pos v).le)
  have hm' v : m v * step v ≤ f (.fin v) := (le_div_iff₀ (step_pos v)).mp (Int.floor_le _)
  let g : Place ℚ → ℝ
    | .inf _ => 0
    | .fin w => k w * step w
  have hg : ∀ v, 0 ≤ g v
    | .inf _ => le_rfl
    | .fin v => mul_nonneg (Int.cast_nonneg (Int.ceil_nonneg (div_nonneg (hm v) (by positivity))))
      (step_pos v).le
  have hg' : ∀ v, g v ≤ f v
    | .inf _ => hf _
    | .fin v => (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (Int.ceil_le.mpr
        (div_le_self (hm v) (by exact_mod_cast hN)))) (step_pos v).le).trans (hm' v)
  have hfl : Light ⇑f := f.hasFiniteSupport
  have hgl : Light g := light_squeeze light_zero hfl hg hg'
  obtain ⟨r, hr, -, hh, he⟩ := exists_prescribed hgl hg (fun v => ⟨_, rfl⟩)
  refine ⟨r, hr, hh.trans (hgl.hasMean.le hfl.hasMean hg'), ?_⟩
  rintro (_ | v) hv
  · exact (hv rfl).elim
  rw [he, abs_neg, abs_of_nonneg (hg (.fin v)), step_eq]
  have hmn : (m v : ℝ) / N * step v ≤ f (.fin v) / N := (div_mul_eq_mul_div ..).trans_le
    (div_le_div_of_nonneg_right (hm' v) (by positivity))
  refine ⟨hg' (.fin v), ?_, fun y hy => ?_⟩
  · nlinarith [Int.ceil_lt_add_one ((m v : ℝ) / N), step_pos v]
  have hy' : |ord v y| ≤ m v := Int.le_floor.mpr <| (le_div_iff₀ (step_pos v)).mpr <| by
    simpa [logv_fin, abs_mul, abs_of_pos (step_pos v)] using hy
  obtain ⟨n, hn⟩ := Menu.Truncate.shift hN hy'
  refine ⟨n, n.property.1, n.property.2, ?_⟩
  change |logv _ y + n.val * -(k v * step v)| ≤ _
  rw [logv_fin, mul_neg, ← mul_assoc, ← neg_add, abs_neg, ← add_mul,
    abs_mul, abs_of_pos (step_pos v)]
  push_cast at hn
  exact (mul_le_mul_of_nonneg_right hn (step_pos v).le).trans hmn

/-- Noise at all scales by powers of two. -/
theorem grid :
    ∃ v : Place ℚ, ¬ v.IsInf ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ r : ℚ, Whole r ∧ r ≠ 0 ∧ height r ≤ L ∧ |L + logv v r| ≤ 1 := by
  classical
  obtain ⟨⟨v, hv⟩⟩ := (inferInstance : Nonempty (PPlace ℚ 2))
  have hlog : logv (.fin v) 2 = -log 2 := by
    simpa [hv, step] using logv_prime v v
  have hh : height (2 : ℚ) = log 2 := by
    have := height_intCast ℚ 2
    rw [Int.norm_eq_abs] at this
    norm_num at this
    exact this
  have hpos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨.fin v, Place.not_isInf_fin _, fun L hL => ?_⟩
  let n := ⌊L / log 2⌋₊
  have hn : (n : ℝ) * log 2 ≤ L :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hL hpos.le))
  refine ⟨2 ^ n, ⟨2 ^ n, by simp⟩, by positivity, ?_, ?_⟩
  · rwa [height_pow, hh]
  · rw [logv, map_pow, Real.log_pow, ← logv, hlog, mul_neg, ← sub_eq_add_neg,
      abs_of_nonneg (sub_nonneg.mpr hn)]
    have hlt : L < ((n : ℝ) + 1) * log 2 :=
      (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
    linarith only [hlt, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.LogDerivatives

/-!
# Algebraic lemmas on logarithmic derivatives

We use dlog Jacobians built from derivations over the small field (rather than over
ℚ as in the previous theorem). This file adapts a few lemmas and handles the base
change needed to transport the dlog determinant. We also prove
two algebraic lemmas towards making independent auxiliary perturbations: selecting with
derivations killing the given data, and proving independence by varying a rescaled log
of an absolute value.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open OAI.NumberTheory.Vojta.Geometry (dlog)

variable {k F I : Type} [Field k] [Field F] [Algebra k F]

def ld (D : Derivation k F F) (x : F) : F := D x / x

section
variable [Fintype I] [DecidableEq I]

def jac (D : I → Derivation k F F) (y : I → F) : F :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))

variable [CharZero F] [CharZero k] {D : I → Derivation k F F} {y : I → F}

lemma ld_mul (d : Derivation k F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ld d (a * b) = ld d a + ld d b :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.ld_mul (d.restrictScalars ℚ) ha hb

lemma ne_of_jac (h : jac D y ≠ 0) (i : I) : y i ≠ 0 :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.ne_zero_of_jac (D := fun i => (D i).restrictScalars ℚ) h i

lemma det_diff_ne (h : jac D y ≠ 0) :
    (Matrix.of fun i j => D i (y j)).det ≠ 0 :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.det_diffMatrix_ne (D := fun i => (D i).restrictScalars ℚ) h

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent k y := by
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  let A := Matrix.of fun i j => D i (y j)
  have he : L ∘ ((KaehlerDifferential.D k F) ∘ y) = A.col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diff_ne h)

lemma jac_expand {J : Type} [Fintype J] [DecidableEq J]
    (D : I → Derivation k F F) {E : J → Derivation k F F}
    {z : J → F} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j l, ld (E j) (z l) = if j = l then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let D' := fun i => (D i).restrictScalars ℚ
  let E' := fun j => (E j).restrictScalars ℚ
  have hDE : Sum.elim D' E' = (fun i => (Sum.elim D E i).restrictScalars ℚ) := by
    funext i; cases i <;> rfl
  have he := OAI.NumberTheory.Vojta.Geometry.Boundary.jac_expand D' (E := E') hy hz hzero hid key n
  rw [hDE] at he
  exact he

end

open IntermediateField

section Transport
variable {E : Type} [Field E] [Algebra k E]
-- Here F need not have k-algebra structure
omit [Algebra k F]

lemma det_ne [Fintype I] [DecidableEq I] [CharZero k]
    (b : Module.Basis I E Ω[E⁄k]) {x : I → E} (hx : AlgebraicIndependent k x) :
    b.det (fun i => dlog k (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have h : LinearIndependent E (fun i => dlog k (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker

variable (φ : E →+* F) (K : Subfield F)
  (hk : ∀ a : k, φ (algebraMap k E a) ∈ K)
  {x : I → E} (hg : adjoin k (Set.range x) = ⊤)
include hk hg

lemma generated (z : E) : φ z ∈ adjoin K (Set.range fun i => φ (x i)) := by
  have hm : z ∈ adjoin k (Set.range x) := by rw [hg]; trivial
  induction hm using adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact subset_adjoin _ _ ⟨_, rfl⟩
  | algebraMap a =>
    exact (adjoin K (Set.range fun i => φ (x i))).algebraMap_mem ⟨_, hk a⟩
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv _ _ h => rw [map_inv₀]; exact inv_mem h
  | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

private lemma lift [CharZero F] (hi : AlgebraicIndependent K (φ ∘ x))
    (d : Derivation k E E) :
    ∃ D : Derivation K F F, ∀ z : E, D (φ z) = φ (d z) := by
  obtain ⟨D, hD⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => φ (d (x i)))
  refine ⟨D, fun z => ?_⟩
  have hm : z ∈ adjoin k (Set.range x) := by rw [hg]; trivial
  induction hm using adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact hD i
  | algebraMap a =>
    rw [d.map_algebraMap, map_zero]
    exact D.map_algebraMap ⟨_, hk a⟩
  | add _ _ _ _ h1 h2 => simp only [map_add, h1, h2]
  | inv _ _ h => simp only [map_inv₀, Derivation.leibniz_inv, smul_eq_mul, map_mul, map_neg,
      map_pow, h]
  | mul _ _ _ _ h1 h2 => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h1, h2]

lemma det_directions [Fintype I] [DecidableEq I] [CharZero F]
    (hi : AlgebraicIndependent K (φ ∘ x)) (b : Module.Basis I E Ω[E⁄k]) :
    ∃ D : I → Derivation K F F, ∀ y : I → E,
      φ (b.det (fun i => dlog k (y i))) = jac D (fun i => φ (y i)) := by
  let d i := (b.coord i).compDer (KaehlerDifferential.D k E)
  choose D hd using fun i => lift φ K hk hg hi (d i)
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog k (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D k E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]

end Transport

/-- From an infinite algebraically independent family, select many members
with differentiations killing an arbitrary finite set. -/
theorem select [CharZero F] (J : Type) [Countable J] [DecidableEq J]
    {u : ℕ → F} (hi : AlgebraicIndependent k u) {s : Set F} (hs : s.Finite) :
    ∃ (f : J → ℕ) (E : J → Derivation k F F),
      (∀ j, ∀ z ∈ s, ld (E j) z = 0) ∧
      (∀ j l, ld (E j) (u (f l)) = if j = l then 1 else 0) := by
  obtain ⟨d, hd⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => Finsupp.single i (u i))
  let S : Set ℕ := ⋃ z ∈ s, (d z).support
  have hS : S.Finite := hs.biUnion fun z _ => Finset.finite_toSet _
  obtain ⟨e, he⟩ := Countable.exists_injective_nat J
  let g := Set.Infinite.natEmbedding Sᶜ hS.infinite_compl
  let f : J → ℕ := fun j => g (e j)
  have hf : Function.Injective f := Subtype.val_injective.comp (g.injective.comp he)
  refine ⟨f, fun j => (Finsupp.lapply (f j)).compDer d, ?_, ?_⟩
  · intro j z hz
    have hz' : f j ∉ (d z).support := fun h => (g (e j)).property (Set.mem_biUnion hz h)
    change d z (f j) / z = 0
    rw [Finsupp.notMem_support_iff.mp hz', zero_div]
  · intro j l
    change d (u (f l)) (f j) / u (f l) = _
    simp only [hd, Finsupp.single_apply, hf.eq_iff, @eq_comm _ l j]
    split
    · exact div_self (hi.ne_zero _)
    · exact zero_div _

section

open MvPolynomial

/-- To get infinitely many independent elements in a class of candidates:
there is an additive slope on products in the relevant subfield, determined
by an ultrametric absolute value, zero on the base field. And achievable
slopes contain a nontrivial interval. -/
theorem exists_independent_of_slopes {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R]
    (v : AbsoluteValue F R) (hv : IsNonarchimedean v)
    (P : Subfield F) (hk : ∀ a : k, algebraMap k F a ∈ P)
    (σ : F → ℝ)
    (he : ∀ x y, v x = v y → σ x = σ y)
    (h0 : ∀ a : k, σ (algebraMap k F a) = 0)
    (hm : ∀ x ∈ P, ∀ y ∈ P, x ≠ 0 → y ≠ 0 → σ (x * y) = σ x + σ y)
    (good : F → Prop)
    {a b : ℝ} (hab : a < b)
    (hu : ∀ r ∈ Set.Ioo a b, ∃ x ∈ P, x ≠ 0 ∧ good x ∧ σ x = r) :
    ∃ u : ℕ → F, (∀ i, good (u i)) ∧ AlgebraicIndependent k u := by
  obtain ⟨s, hs, hi⟩ := OAI.NumberTheory.Vojta.Geometry.Boundary.exists_indep_in ℚ ℕ
    (by rwa [Cardinal.Real.Ioo_countable_iff, not_le] : ¬ (Set.Ioo a b).Countable)
  have hli : LinearIndependent ℕ s := hi.linearIndependent.restrict_scalars' ℕ
  choose u huP hu0 hgood hσ using fun i => hu (s i) (hs i)
  refine ⟨u, hgood, algebraicIndependent_iff.mpr fun p hp => by_contra fun hp0 => ?_⟩
  have term (m : ℕ →₀ ℕ) (c : k) (hc : c ≠ 0) :
      aeval u (monomial m c) ∈ P ∧ aeval u (monomial m c) ≠ 0 ∧
      σ (aeval u (monomial m c)) = Finsupp.linearCombination ℕ s m := by
    induction m using Finsupp.induction_single_one with
    | zero =>
      rw [show monomial 0 c = (C c : MvPolynomial ℕ k) from rfl, aeval_C, map_zero]
      exact ⟨hk _, (map_ne_zero _).mpr hc, h0 _⟩
    | step m i ih =>
      rw [monomial_add_single, pow_one, map_mul, aeval_X, map_add,
        Finsupp.linearCombination_single, one_smul]
      refine ⟨P.mul_mem ih.1 (huP i), mul_ne_zero ih.2.1 (hu0 i), ?_⟩
      rw [hm _ ih.1 _ (huP i) ih.2.1 (hu0 i), ih.2.2, hσ]
  rw [p.as_sum, map_sum] at hp
  let t m := aeval u (monomial m (p.coeff m))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun m => v (t m))
    (by simpa [Finset.nonempty_iff_ne_empty] using hp0)
  have ht (l) (hl : l ∈ p.support) := term l _ (mem_support_iff.mp hl)
  have hv' := hv.apply_sum_eq_of_lt t (fun z => v.map_neg z) hm fun l hl hne =>
    (hmax l hl).lt_of_ne fun h =>
      hne (hli ((ht l hl).2.2.symm.trans ((he _ _ h).trans (ht m hm).2.2)))
  exact (v.pos (ht m hm).2.1).ne (v.map_zero.symm.trans ((congrArg v hp).symm.trans hv'))

end

lemma exists_denominator {J : Type} [Fintype J] (R : Subring F) (y : J → F)
    (hy : ∀ j, y j ∈ Subfield.closure (R : Set F)) (hy0 : ∀ j, y j ≠ 0) :
    ∃ z ∈ R, z ≠ 0 ∧ ∀ j, z * y j ∈ R := by
  classical
  have q (j) : ∃ a ∈ R, ∃ b ∈ R, a / b = y j := by
    simpa using Subfield.mem_closure_iff.mp (hy j)
  choose a ha b hb e using q
  have hn j : b j ≠ 0 := by
    intro h; apply hy0 j
    rw [← e, h, div_zero]
  refine ⟨∏ j, b j, prod_mem (fun j _ => hb j),
    Finset.prod_ne_zero_iff.mpr (fun j _ => hn j), fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc, ← e,
    mul_div_cancel₀ _ (hn j)]
  exact mul_mem (prod_mem (fun j' _ => hb j')) (ha j)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.TransferOfAuxiliaries

/-!
# Transferring the auxiliaries

Denominators, rounding and noise grid.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

class AuxiliaryLaws (M : ManySortedModel C) [M.Basic] : Prop where
  zero : Whole (0 : M.Q)
  one : Whole (1 : M.Q)
  mul {x y : M.Q} : Whole x → Whole y → Whole (x * y)
  den (x : M.Q) :
    ∃ r : M.Q, r ≠ 0 ∧ Whole r ∧ M.height r ≤ M.height x ∧ Whole (x * r) ∧
      ∀ v : M.Place .rat, ¬v.IsInf → M.logAbs r v = -max (M.logAbs x v) 0
  rounding (f : M.Cost .rat) :
    (∀ v, 0 ≤ f v) → ∀ (N : M.Z), 0 < N →
      ∃ r : M.Q, r ≠ 0 ∧ M.height r ≤ M.mean f ∧
        ∀ v : M.Place .rat, ¬v.IsInf →
          |M.logAbs r v| ≤ f v ∧ |M.logAbs r v| ≤ v.step + f v / M.ofInt N ∧
          ∀ y, |M.logAbs y v| ≤ f v → ∃ n : M.Z, -N ≤ n ∧ n ≤ N ∧
            |M.logAbs y v + M.ofInt n * M.logAbs r v| ≤ f v / M.ofInt N
  grid : ∃ v : M.Place .rat, ¬v.IsInf ∧ ∀ L : M.R, 0 ≤ L →
    ∃ r : M.Q, Whole r ∧ r ≠ 0 ∧ M.height r ≤ L ∧ |L + M.logAbs r v| ≤ 1

def auxiliaryLaws : ManySortedModel.Event (fun M : ManySortedModel C => ∀ [M.Basic], AuxiliaryLaws M) := by
  at_generic M =>
  intro _
  constructor <;> transfer <;> intro c
  · exact ⟨0, Int.cast_zero⟩
  · exact ⟨1, Int.cast_one⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, Int.cast_mul ..⟩
  · intro x
    obtain ⟨r, hr, hd, hh, hn, he⟩ := OAI.NumberTheory.Vojta.Geometry.Boundary.exists_den x
    refine ⟨r, hr, IsIntegrallyClosed.isIntegral_iff.mp hd, hh,
      IsIntegrallyClosed.isIntegral_iff.mp hn, ?_⟩
    rintro (_ | v) h
    · exact (h rfl).elim
    · exact he v
  · exact World.rounding
  · exact World.grid

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.JetInterpretation

/-!
# Jets and avoidance interpreted externally

We can name the coordinates of external algebraic charts over the small field,
with their derivatives in finitely many directions, as ratios of polynomials
in our jet predicate. This gives the crucial bounded jet hypotheses of the
transferred estimate. Conversely in external finite dimensions and bounded depth,
the pairs used for avoidance give actual external polynomial evaluations.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} {d : ℕ} (e : I ≃ Fin d) {H : M.R} (h : Unlimited H)

section Naming

open IntermediateField

variable [Packing M .rat] [Packing M vec]

abbrev small : Subfield M.Q := M.smallField .rat h

variable (D : I → Derivation (small h) M.Q M.Q) (x : I → M.Q)

/-- Having a jet at `x` correct in value and all given directions. -/
def Named (B L : M.R) (v : M.Q) : Prop :=
  Jet d (bundle e x) (bundle e fun j => bundle e fun i => D j (x i))
    B L v (bundle e fun j => D j v)

variable {e h D x} [Rules M]

private theorem named_small {v : M.Q} (hv : v ∈ small h) (hz : Whole v) :
    Named e h D x 0 (M.height v) v := by
  apply Rules.const hz
  refine all_idx M e ?_
  intro j
  rw [bundle_apply]
  exact (D j).map_algebraMap ⟨v, hv⟩

variable [AuxiliaryLaws M]
variable (e h D x)

private def namedRing : Subring M.Q where
  carrier := {v | ∃ B L, Limited B ∧ Little H L ∧ Named e h D x B L v}
  zero_mem' := ⟨0, _, Limited.zero, show (0 : M.Q) ∈ small h from zero_mem _,
    named_small (zero_mem _) AuxiliaryLaws.zero⟩
  one_mem' := ⟨0, _, Limited.zero, show (1 : M.Q) ∈ small h from one_mem _,
    named_small (one_mem _) AuxiliaryLaws.one⟩
  neg_mem' := by
    rintro v ⟨B, L, hb, hl, hv⟩
    refine ⟨_, _, hb, hl, Rules.neg hv (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  add_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.max hb', (Limited.one.little h).add (hl.max hl'),
      Rules.add hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  mul_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.add hb', hl.add hl', Rules.mul hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]

private theorem named_of_mem {v : M.Q} (hv : v ∈ adjoin (small h) (Set.range x)) :
    v ∈ Subfield.closure (namedRing e h D x : Set M.Q) := by
  induction hv using adjoin_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    refine Subfield.subset_closure ⟨1, 0, Limited.one, Little.zero h.nonneg, ?_⟩
    unfold Named
    nth_rw 1 [← bundle_apply e x i]
    refine Rules.coord (idx_lt M e i) (all_idx M e (fun j => ?_))
    simp [bundle_apply]
  | algebraMap a =>
    obtain ⟨r, hr, wr, hd, wn, -⟩ := AuxiliaryLaws.den (a : M.Q)
    have hr' : r ∈ small h := (show Little H _ from a.property).of_le (M.height_nonneg r) hd
    have hn : a.val * r ∈ small h := mul_mem a.property hr'
    rw [show algebraMap (small h) M.Q a = a.val * r / r by rw [mul_div_cancel_right₀ _ hr]; rfl]
    exact div_mem
      (Subfield.subset_closure ⟨_, _, Limited.zero, hn, named_small hn wn⟩)
      (Subfield.subset_closure ⟨_, _, Limited.zero, hr', named_small hr' wr⟩)
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  | inv _ _ h => exact inv_mem h

/-- Name all coordinates with common denominator, degree and size bounds. -/
theorem named {J : Type} [Fintype J] (y : J → M.Q)
    (hy : ∀ j, y j ∈ adjoin (small h) (Set.range x)) (hy0 : ∀ j, y j ≠ 0) :
    ∃ B L z, Limited B ∧ Little H L ∧ z ≠ 0 ∧ Named e h D x B L z ∧
      ∀ j, Named e h D x B L (z * y j) := by
  obtain ⟨z, hz, hz0, hn⟩ := exists_denominator _ y
    (fun j => named_of_mem e h D x (hy j)) hy0
  let f : Option J → M.Q := fun o => o.elim z (fun j => z * y j)
  have hf : ∀ o, f o ∈ namedRing e h D x := by
    rintro (_|j)
    · exact hz
    · exact hn j
  choose B L hb hl hf' using hf
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image _ B Finset.univ_nonempty
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image _ L Finset.univ_nonempty
  have hn' (o) : Named e h D x (B p) (L q) (f o) :=
    Rules.mono (hf' o) (hp _ (Finset.mem_univ o)) (hq _ (Finset.mem_univ o))
  exact ⟨_, _, _, hb p, hl q, hz0, hn' none, fun j => hn' (some j)⟩

end Naming

open MvPolynomial

theorem avoidance [Packing M .rat] [Rules M]
    (x : I → M.Q) (hi : AlgebraicIndependent (small h) x)
    {L} (hL : Little H L) (D : ℕ) (y : Vec M) :
    ∀ b, Pair d (bundle e x) y L ((D : M.N) + M.pow ((D : M.N) + 1) d) 0 b → b = 0 := by
  let y' : I → M.Q := fun i => y (idx M e i)
  have realize (n : ℕ) (a b : M.Q) (hp : Pair d (bundle e x) y L n a b) :
      ∃ p : MvPolynomial I (small h), aeval x p = a ∧ aeval y' p = b := by
    induction n generalizing a b with
    | zero =>
      rw [Nat.cast_zero] at hp
      obtain ⟨rfl, ha⟩ := Rules.pair_zero hp
      exact ⟨MvPolynomial.C ⟨a, hL.of_le (M.height_nonneg a) ha⟩, aeval_C _ _, aeval_C _ _⟩
    | succ n ih =>
      rw [Nat.cast_succ] at hp
      rcases Rules.pair_succ hp with h₁ | h₂ | h₃
      · exact ih _ _ h₁
      · obtain ⟨u, v, s, t, huv, hst, rfl, rfl⟩ := h₂
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨q, rfl, rfl⟩ := ih _ _ hst
        exact ⟨p + q, map_add .., map_add ..⟩
      · obtain ⟨u, v, k, huv, hk, rfl, rfl⟩ := h₃
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨i, rfl⟩ := exists_idx M e hk
        exact ⟨p * X i, by simp [bundle_apply], by simp [y']⟩
  intro b hb
  obtain ⟨p, hp, rfl⟩ := realize (D + (D + 1) ^ d) 0 b (by push_cast; exact hb)
  rw [algebraicIndependent_iff.mp hi p hp, map_zero]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

/-!
# Menus over the small field

A system of charts in external finite dimensions and their directional derivatives.
We will bound the mean gain for such a menu under various conditions.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

/-- A family of charts in `I` coordinates with nondegenerate dlog Jacobian
for common directions over the field of small elements. The charts lie at the
given height scale; one of them generates the others over the small field. -/
structure Menu (h : Unlimited H) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation (small h) M.Q M.Q
  y : A → I → M.Q
  j : A → M.Q
  base : A
  jacobian (a) : jac D (y a) = j a
  j_ne (a) : j a ≠ 0
  generates (a i) : y a i ∈ IntermediateField.adjoin (small h) (Set.range (y base))
  modest (a i) : y a i ∈ M.modestField .rat h

namespace Menu

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

def Integral : Prop := ∀ a i, Whole (P.y a i)

theorem jac_ne (a) : jac P.D (P.y a) ≠ 0 := by rw [P.jacobian]; exact P.j_ne _

theorem y_ne (a i) : P.y a i ≠ 0 := ne_of_jac (P.jac_ne a) i

end Menu

/-- Mean gain bound with full charge. Stated in the form that for any cost `g`
dominated pointwise by gains, its mean is bounded above by little-o of the scale. -/
def FullBound (h : Unlimited H) (integral : Prop) : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : Menu h I A),
    (integral → P.Integral) →
  ∀ (g : M.Cost .rat),
    (∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - full (P.y a) v) →
    Minor H (M.mean g)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
