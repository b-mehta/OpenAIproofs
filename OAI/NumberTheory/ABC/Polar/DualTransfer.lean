module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import OAI.NumberTheory.ABC.Witt.WeightsBasic
public import OAI.NumberTheory.ABC.Homogeneous
public import OAI.NumberTheory.ABC.Witt.Translate
public import OAI.NumberTheory.ABC.Witt.Bounds
public import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Polar.DualPrimitives
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.ABC.Polar.Retraction
public import OAI.NumberTheory.ABC.Polar.DualPairing

section
-- merged from OAI.NumberTheory.ABC.Polar.DualAction

/-!
# Lowering operators

An action here means a commuting family of operators on a polynomial space
indexed by the same variables, packaged via substitution. We pair a polynomial
in the operators with a polynomial in the variables by applying the operator
and taking constant term. We prove a short criterion for perfectness on a
truncated range when there are finitely many variables with weights at
least one. If each operator lowers degree by the weight of the corresponding
variable, and only constants are killed by all the operators (in that range),
we have a perfect pairing in the range.

Here the polynomial on the operator side is formal/symbolic too — perfectness
both implies it has no relations (in the range) and identifies it with all the
distributions (in the range), in the application to Witt vectors.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- A family of commuting operators on polynomial space. -/
abbrev Action (σ K : Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)

namespace Action

variable {σ K : Type*} [Field K]

open scoped IsMulCommutative in
lemma exists_of_commute (op : σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j, Commute (op i) (op j)) : ∃ a : Action σ K, ∀ i, a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j)
  let f : σ → S := fun i => ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S.val.comp (aeval f), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

variable (a : Action σ K)

theorem C_apply (r : K) (x : MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq, a.commutes]; rfl

/-- Pair an operator with a polynomial by constant term of its action. -/
def pair : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)

lemma pair_apply (u x : MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl

lemma pair_mul (u v x : MvPolynomial σ K) : a.pair (u * v) x = a.pair u (a v x) := by
  rw [pair_apply, map_mul]; rfl

lemma pair_one (x : MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply, map_one]; rfl

/-- Each operator lowers weights as expected (checked on generators). -/
@[expose] def Lowers (w : σ → ℝ) : Prop :=
  ∀ (i : σ) {g : MvPolynomial σ K} {d : ℝ}, Homog w d g → Homog w (d - w i) (a (X i) g)

namespace Lowers
variable {a} {w : σ → ℝ}

lemma homog (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Homog w e u) (hg : Homog w d g) : Homog w (d - e) (a u g) := by
  have hu' : IsWeightedHomogeneous w u e := fun _ h => hu _ (mem_support_iff.mpr h)
  clear hu
  induction hu' using Homogeneous.induction_on_C_add_X generalizing g d with
  | zero => simp
  | C => rw [C_apply, sub_zero]; exact hg.smul _
  | add _ _ _ _ _ hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (hp hg).add (hq hg)
  | mul_X _ _ i _ ih =>
    rw [mul_comm, map_mul, ← sub_sub]
    exact ha i (ih hg)

lemma graded (ha : a.Lowers w) : GradedPair a.pair w := by
  intro m n h
  apply (sub_eq_zero.mp ?_).symm
  by_contra hn
  exact h (by
    rw [pair_apply]
    exact (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).constantCoeff_eq_zero (Ne.symm hn))

lemma deg (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Low w e u) (hg : Deg w d g) : Deg w (d - e) (a u g) := by
  rw [u.as_sum, map_sum, LinearMap.sum_apply]
  refine Deg.sum fun m hm => ?_
  rw [g.as_sum, map_sum]
  exact Deg.sum fun n hn =>
    (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).deg.mono
      (sub_le_sub (hg n hn) (hu m hm))

end Lowers
end Action

/-- The induction we use on real bounds, descending by at least one. -/
@[elab_as_elim] lemma weight_induction {P : ℝ → Prop} (d : ℝ)
    (neg : ∀ e, e < 0 → P e)
    (step : ∀ e, 0 ≤ e → (∀ t, t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)

variable {σ K : Type*} [Field K]

/-- Subspace of polynomials of bounded degree (`Deg`). -/
abbrev through (K : Type*) [Field K] (w : σ → ℝ) (d : ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}

/-- Perfect pairing criterion. -/
lemma Action.Lowers.perfect [Finite σ] {a : Action σ K} {w : σ → ℝ}
    (ha : a.Lowers w) (hw : ∀ i, 1 ≤ w i) {d : ℝ}
    (kernel : ∀ g, Deg w d g → constantCoeff g = 0 → (∀ i, a (X i) g = 0) → g = 0) :
    PerfectOn a.pair (through K w d) := by
  have hw' (i : σ) := lt_of_lt_of_le zero_lt_one (hw i)
  have : Finite ↥({m | Finsupp.weight w m ≤ d} : Set _) := finite_weight_le hw' d
  have : FiniteDimensional K (through K w d) := Module.Finite.of_basis (basisRestrictSupport ..)
  suffices ∀ e ≤ d, ∀ g, Deg w e g → (∀ u, Deg w e u → a.pair u g = 0) → g = 0 from
    PerfectOn.of_right (this d le_rfl)
  intro e
  induction e using weight_induction with
  | neg e he =>
    exact fun _ _ hg _ => ((Low.any fun i => (hw' i).le).high he).eq_zero hg
  | step e he ih =>
    intro hed g hg h
    apply kernel _ (hg.mono hed)
    · rw [← a.pair_one]
      exact h _ (Deg.one he)
    intro i
    refine ih (e - w i) (sub_le_sub_left (hw i) _)
      ((sub_le_self _ (hw' i).le).trans hed) _ (ha.deg (Low.X le_rfl) hg) ?_
    intro u hu
    rw [← a.pair_mul]
    exact h _ (by simpa using hu.mul (Deg.X (le_refl (w i))))

/-! ## Intertwining -/

/-- An intertwining property on the generators suffices. -/
lemma intertwine {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a : MvPolynomial σ K →ₐ[K] Module.End K V) (b : MvPolynomial σ K →ₐ[K] Module.End K W)
    (f : V →ₗ[K] W) (hf : ∀ i v, f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq, a.commutes, b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, ih, hf]
    rfl

lemma Action.commutes_with (a : Action σ K) (f : Module.End K (MvPolynomial σ K))
    (h : ∀ i x, f (a (X i) x) = a (X i) (f x)) (u x : MvPolynomial σ K) :
    f (a u x) = a u (f x) :=
  intertwine a a f h u x

/-! ## Further graded pairing lemmas -/

/-- If the functional vanishes above the range, the pairing equation solved by
`PerfectOn.response` holds on the entire space. -/
lemma GradedPair.apply_response_all {w : σ → ℝ} {d : ℝ}
    {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h : GradedPair b w)
    (hp : PerfectOn b (through K w d)) (l : Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m, d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y : MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m, _, hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm' : b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n, hn, h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)

lemma PerfectOn.ext_monomial {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d : ℝ} (hp : PerfectOn b (through K w d))
    {g f : MvPolynomial σ K} (hg : Deg w d g) (hf : Deg w d f)
    (h : ∀ m, Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m, hm, e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))

lemma GradedPair.zero_of_deg_lt {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d e : ℝ} (hb : GradedPair b w)
    {u f : MvPolynomial σ K} (hu : Homog w e u) (hf : Deg w d f) (h : d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m, hm, n, hn, e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))

lemma Action.Lowers.deg' {a : Action σ K} {w : σ → ℝ} (ha : a.Lowers w) (hw : ∀ i, 0 ≤ w i)
    (u) {d : ℝ} {g} (hg : Deg w d g) : Deg w d (a u g) := by
  simpa using ha.deg (u := u) (Low.any hw) hg

end OAI.NumberTheory.ABC.Polar
end
end

end

section
-- merged from OAI.NumberTheory.ABC.Polar.DualPull

/-!
# Linear maps on Witt variables

This file gives the change-of-variables formula for Taylor coefficients
under pullback by an integral matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type*} [Fintype J] {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

/-- Encode by an integer matrix. -/
def encode (A : I → J → ℤ) : (J → K) →+ (I → K) where
  toFun x i := ∑ j, (A i j : K) * x j
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]

variable (A : I → J → ℤ)

lemma encode_apply (x : J → K) (i : I) : encode A x i = ∑ j, (A i j : K) * x j := rfl

lemma map_encode {L : Type*} [CommRing L] (g : K →+* L) (x : J → K) (i : I) :
    g (encode A x i) = encode A (fun j => g (x j)) i := by simp [encode_apply]

variable (p) in
/-- Pullback by the encoding. -/
def pull : WP I s K →ₐ[K] WP J s K :=
  waeval (encode A (wx (p := p)))

lemma waeval_pull {L : Type*} [CommRing L] [Algebra K L]
    (x : J → W p s L) (f : WP I s K) :
    waeval x (pull p A f) = waeval (encode A x) f := by
  rw [pull, algHom_waeval]
  exact waeval_congr (fun _ => by simp [map_encode]) f

variable (p)

lemma constantCoeff_pull (f : WP I s K) : constantCoeff (pull p A f) = constantCoeff f := by
  simpa using waeval_pull A (0 : J → W p s K) f

/-- Compute each Taylor coefficient after pullback. The sum itself is also
pulled back. This makes covariance of invariant operators easy to read off. -/
lemma invDeriv_pull (m : J × Fin s →₀ ℕ) (f : WP I s K) :
    invDeriv p m (pull p A f) =
      pull p A (∑ n ∈ invSupport p f, monomial n ((pull p A (invDeriv p n f)).coeff m)) := by
  let x : J → W p s (WP J s (WP J s K)) := wx
  let y : J → W p s (WP J s (WP J s K)) := fun i => W.map C (wx i)
  have ex (g : WP J s K) : waeval x g = map C g := by
    rw [waeval, ← aeval_map_algebraMap (WP J s K)]
    exact waeval_wx (p := p) _
  have ey (g : WP J s K) : waeval y g = C g :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom K _ _) g).symm
  have e0 : invDeriv p m (pull p A f) = (waeval (y + x) (pull p A f)).coeff m := by
    rw [← waeval_wx (p := p) (invDeriv p m _), waeval_invDeriv]
    rfl
  rw [e0, add_comm y x, waeval_pull, map_add, waeval_add, coeff_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← waeval_pull, ← waeval_pull, ex, ey, mul_comm, coeff_C_mul_apply, coeff_map_apply]
  rw [mul_comm, C_mul', ← map_smul, smul_monomial, smul_eq_mul, mul_one]

lemma homog_encode (i : I) :
    WHomog (wt p) 1 (encode A (wx (p := p) (s := s) (R := K)) i) := by
  rw [encode_apply]
  refine WHomog.sum fun j _ => ?_
  simpa using WHomog.mul
    (WHomog.map_C (x := (A i j : W p s K))) (WHomog.wx (i := j))

variable {p}

lemma pull_homog {d : ℝ} {f : WP I s K}
    (hf : Homog (wt p) d f) : Homog (wt p) d (pull p A f) :=
  hf.waeval_wt (homog_encode p A)

lemma pull_deg {d : ℝ} {f : WP I s K}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull p A f) :=
  hf.waeval_wt (fun i => (homog_encode p A i).deg)

end OAI.NumberTheory.ABC.Polar
end
end

end

section
-- merged from OAI.NumberTheory.ABC.Polar.DualWittAction

/-!
# A polynomial presentation of Witt distributions in low weights

Work over a field of characteristic `p`, on finitely many Witt variables of
length `s ≥ 1`. We build an action on scalar polynomials in these variables
by the operators for extracting slot-zero increments of exponent `p ^ h` for
`h < s`. If they all kill a polynomial of degree below `p ^ s`,
lower-weight induction and commutation show that each of its (positive)
Taylor coefficients is constant as a function of the base point. Thus it is,
up to a constant, additive. A formally additive polynomial on Witt vectors can
involve only the base slots: such a function kills pW, which is exactly
the kernel of the base over perfect fields. Additive polynomial classification
then shows that our extractions would have detected any nonconstant term.

Consequently our action exhibits a perfect pairing on each truncated range of
weights below `p ^ s`. This uses that we're on genuine Witt vectors, before the
first specialization of §5.3. For the specialized group law, the description
of the additive polynomials and thus of dual generators can be different.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p) in
/-- Multi-index for the test distribution indexed by a slot. -/
@[expose] def tests (i : I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1, 0) (p ^ i.2.val)

lemma tests_ne_zero (i : I × Fin s) : tests p i ≠ 0 := by
  simp [tests, (Fact.out (p := p.Prime)).ne_zero]

/-! ## Additive polynomials -/

/-- An additive polynomial in Witt coordinates has only base p-power monomials. -/
private lemma additive_monomials [Finite I] [CharP K p] (f : WP I s K)
    (h : ∀ x y : I → W p s (AlgebraicClosure K),
      waeval (x + y) f = waeval x f + waeval y f)
    {m : I × Fin s →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i : I, ∃ e : ℕ, m = Finsupp.single (i, 0) (p ^ e) := by
  -- Work on points over an infinite perfect field.
  let L := AlgebraicClosure K
  let F : (I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y : I → W p s L) (hx : ∀ i, W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p : W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have : x - y = p • z := funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub, this, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let g := map (algebraMap K L) f
  let pack (x : I × Fin s → L) (i : I) : W p s L := W.mk fun j => x (i, j)
  have he x : eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z : I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0}, z i = x i + y i) :
      eval z g = eval x g + eval y g := by
    rw [he, he, he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply, map_add]; exact hz (i, 0) rfl
  have hm' : m ∈ g.support := by
    rw [mem_support_iff, coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i, j⟩, hj, e, he⟩ := single_of_eval_add p h' hm'
  exact ⟨i, e, (show j = 0 from hj) ▸ he⟩

omit [NeZero s] in
/-- When all positive Taylor operators are constant,
the polynomial minus its constant term is additive. -/
private lemma additive_of_invDeriv_constant (f : WP I s K)
    (h : ∀ m ≠ 0, invDeriv p m f = C (f.coeff m))
    {L : Type} [Field L] [Algebra K L] (x y : I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x + y) g = waeval x g + waeval y g := by
  suffices waeval (x + y) f - waeval (x + 0) f =
      waeval (0 + y) f - waeval (0 + 0 : I → W p s L) f by
    rw [add_zero, zero_add, zero_add, waeval_zero] at this
    simp only [map_sub, waeval_C]
    rw [sub_eq_iff_eq_add.mp this, add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst m
    simp
  · rw [h m hm, waeval_C, waeval_C]

/-! ## The lowering action -/

private lemma exists_wlower :
    ∃ a : Action (I × Fin s) K, ∀ i, a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, invDeriv_comm]

variable (p) in
/-- Operators generated by the test distributions. -/
def wlower : Action (I × Fin s) K := (exists_wlower (p := p)).choose

variable (p) in
lemma wlower_X (i : I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i

lemma shift_wlower (z : I → W p s K) (u f : WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..

variable (p) in
lemma invDeriv_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..

variable (p) in
lemma coeff_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  rw [← constantCoeff_invDeriv p, invDeriv_wlower, Action.pair_apply]

variable (p)

omit [NeZero s] in
lemma slot_weight_ge_one {m : I × Fin s →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1 : I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have : 1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this

omit [Fact p.Prime] in
lemma wt_tests (i : I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests, wt, Finsupp.weight_single]

/-! ## Perfectness in low weights -/

lemma wlower_scaled (v : I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests, Finsupp.weight_single, scaledWt, wt, mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)

lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e : scaledWt p (1 : I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1

variable [CharP K p]

/-- Kernel test for the distribution generators. -/
lemma wlower_kernel [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s)
    (g : WP I s K) (hg : Deg (wt p) d g)
    (h : ∀ i, wlower p (X i) g = 0) : g = C (constantCoeff g) := by
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m : I × Fin s →₀ ℕ) (hm : m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower, h i, map_zero]
    ext m
    by_cases hm : m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C, ite_eq_right (Ne.symm hm)]
    by_contra h0
    have hm' : m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff, coeff_C, Ne.symm hm] using h0
    obtain ⟨i, n, rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn : n < s := (pow_lt_pow_iff_right₀ (show 1 < (p : ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt, Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change g.coeff (tests p (i, ⟨n, hn⟩)) = _
    rw [← constantCoeff_invDeriv p, ← wlower_X, h, map_zero]

/-- Polynomial algebra presentation through weights strictly below `p ^ s`. -/
lemma wlower_perfect [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h, h0, map_zero]

end OAI.NumberTheory.ABC.Polar
end
end

end

section
-- merged from OAI.NumberTheory.ABC.Polar.DualPush

/-!
# Pushing distributions along the encoding

The transpose of pullback acts on test distributions. We compute it
on the low-weight generators and prove the linear-part formula; see
`image_coeff`, `pair_pull`. Its linear part can be tested directly
on the corresponding primitive elements of the coalgebra (= additive
polynomials).
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p)

/-! ## Linear coefficient extraction by primitives -/

/-- The additive polynomial dual to a generator. -/
@[expose] def additive (i : I × Fin s) : WP I s K :=
  X (i.1, 0) ^ (p ^ i.2.val)

lemma tests_injective : Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw : wt p i = wt p j := by rw [← wt_tests, ← wt_tests, h]
  have e : i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p : ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1, 0)
  simp [tests, ne_comm.mp he, (Fact.out (p := p.Prime)).ne_zero] at this

lemma coeff_tests_additive (i j : I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive, MvPolynomial.coeff, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_unit (u : WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply, Action.C_apply, ← C_mul', mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X u i _ =>
    have : wlower p (X i) (1 : WP I s K) = 0 := by
      rw [wlower_X, ← C_1, invDeriv_C, ite_eq_right (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul, this]
    simp

variable [CharP K p]

lemma wlower_X_additive (i j : I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _), waeval_invDeriv, additive]
  rw [map_pow, waeval_X, ← W.base_apply, map_add, W.base_map, base_wx, base_wx,
      add_pow_char_pow, ← C_pow, coeff_add_apply, coeff_C_apply,
      ite_eq_right (Ne.symm (tests_ne_zero j)), zero_add,
      MvPolynomial.coeff, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_additive (u : WP I s K) (i : I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply, Action.C_apply, ← C_mul']
    simp [additive, (Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, coeff_add_apply, h₁, h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul, wlower_X_additive, MvPolynomial.coeff, coeff_mul_X']
    by_cases h : i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h, Ne.symm h]

variable [Fintype I] [Fintype J]

omit [Fintype I] in
lemma pull_additive (A : I → J → ℤ) (i : I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j, C (A i.1 j : K) * additive p (j, i.2) := by
  rw [additive, pull, map_pow, waeval_X, ← W.base_apply, map_encode, encode_apply, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, base_wx, map_intCast, ← iterateFrobenius_def, map_intCast]
  rfl

/-! ## Pushforward as polynomial substitution -/

variable (A : I → J → ℤ)

/-- Pushforward on a distribution generator. -/
def image (j : J × Fin s) : WP I s K :=
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)

lemma pair_image (j : J × Fin s) (f : WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  rw [← LinearMap.flip_apply (wlower p).pair (image p A j) f]
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)

lemma image_homog (j : J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -, e, hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm

/-- The linear part is given by the encoding matrix. -/
lemma image_coeff (i : I) (j : J) (h : Fin s) :
    (image p A (j, h)).coeff (Finsupp.single (i, h) 1) = (A i j : K) := by
  classical
  rw [← pair_additive p, pair_image, pull_additive, coeff_sum_apply]
  simp only [coeff_C_mul_apply, coeff_tests_additive]
  simp

/-- Chain rule for a generator. -/
lemma chain_image (j : J × Fin s) (f : WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X, invDeriv_pull]
  apply congrArg
  ext m
  change coeff m _ = coeff m _
  rw [coeff_wlower, pair_image, coeff_sum_apply]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]

lemma chain_poly (u : WP J s K) (f : WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply, aeval_X]
  exact chain_image ..

/-- Substitution by `image` indeed implements pushforward. -/
lemma pair_pull (u : WP J s K) (f : WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly, constantCoeff_pull, Action.pair_apply]

end OAI.NumberTheory.ABC.Polar
end
end

end

section
-- merged from OAI.NumberTheory.ABC.Polar.RetractionAPI

/-!
# Using a triangular retraction

`Retraction.aeval_mul` gives the module identity for any homogeneous input,
and `TriRetraction.kill_channel` turns the individual variable caps into
vanishing above the channel degree bound sqP.
-/

public section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar
variable {I J : Type*}

namespace Retraction
variable {K : Type*} [CommSemiring K]
  {wI : I → ℕ} {wJ : J → ℕ} {E : J → MvPolynomial I K}
  {D : ℕ} {cap : I → ℕ} (r : Retraction wI wJ E D cap)

/-- Extend `intertwines` to arbitrary homogeneous `f`. -/
lemma aeval_mul (hE : ∀ j, IsWeightedHomogeneous wI (E j) (wJ j))
    {f : MvPolynomial J K} {g : MvPolynomial I K} {m n : ℕ}
    (hf : IsWeightedHomogeneous wJ f m) (hg : IsWeightedHomogeneous wI g n)
    (hD : m + n ≤ D) :
    r.L (aeval E f * g) = f * r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add, add_mul, add_mul, map_add, hp hD, hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i), map_mul (aeval E), aeval_X, mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega), ih (by omega), mul_assoc]

/-- The caps imply vanishing on monomials outside the box. -/
lemma kill_support {g : MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i, cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), monomial_add_single,
    mul_comm, r.kill]

end Retraction

/-- If one channel is over weight sqP, at least one of the caps is reached. -/
lemma TriRetraction.kill_channel {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) (i : I)
    {g : MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support, s * q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _ : Fin s, q * p ^ (s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i, a) * p ^ a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q * p ^ (s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q * p ^ k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]

end OAI.NumberTheory.ABC.Polar
end

end

/-!
# Transposing the retraction

We obtain the desired extension of Witt polynomials by transposing a module
retraction (cf. §5.2). Here our module retraction is supplied directly on
the polynomial presentation in the truncated range.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {I J : Type}

/-! ## Crossing from real weights (Witt degree) to natural weights (retraction system) -/

lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]

lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]

variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]

lemma image_isWeightedHomogeneous (A : I → J → ℤ) (j : J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight, wt] using image_homog p A j

/-! ## Construction and degree bounds -/

variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)

/-- Witt polynomial polarization via duality. -/
def transfer : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)

lemma transfer_deg (g : WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _

lemma pair_transfer (g : WP J s (ZMod p)) {u : WP I s (ZMod p)} (hu : Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu

lemma ret_monomial_homog (m : I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt, homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)

/-- Gradedness of the transfer. -/
lemma support_transfer (g : WP J s (ZMod p)) {m}
    (hm : m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support, Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k, hk, n, hn', e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n, hn', by rw [← e', ret_monomial_homog r m' _ hk, e]⟩

lemma transfer_one : transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)), r.one, Action.pair_one]
    simp
  rw [coeff_one, ite_eq_right (Ne.symm hm)]
  by_contra h
  obtain ⟨n, hn, e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one, Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e, hn, map_zero]; exact zero_lt_one)

/-- Channel degree bound. -/
lemma transfer_axis [DecidableEq I] (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ s * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)

/-! ## Equivariance -/

/-- The dual of the module property. We apply the action on the transferred
polynomial before pulling back, so we are probing even transverse directions. -/
lemma pull_wlower_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    {m : ℕ} {u : WP I s (ZMod p)} (hu : IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv : IsWeightedHomogeneous (genWeight p) (monomial d (1 : ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n + m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]

/-- Evaluate `pull_wlower_transfer` at a translating point. -/
lemma shift_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    (z : J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm), Action.pair_apply, Action.pair_apply,
    ← shift_wlower, ← shift_wlower, constantCoeff_shift, constantCoeff_shift,
    ← waeval_pull, pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]

lemma jet_transfer {f g : WP J s (ZMod p)} (hf : Deg (wt p) D f) (hg : Deg (wt p) D g)
    {z : J → W p s (ZMod p)} {b : ℝ}
    (h : Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub, shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n, hn, e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e

end OAI.NumberTheory.ABC.Polar
