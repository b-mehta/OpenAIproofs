module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.UniversalIdentity
import OAI.NumberTheory.ABC.Witt.WeightsSubst
public import OAI.NumberTheory.Vojta.Geometry.WittTransition.JacobianPolynomial

/-!
# Rational chart certificate from transitions and concentration

Here we obtain `RationalCertificate` by feeding the transition paths into
`LongJets`. In particular we have to descend from positive-slot polynomials with
coefficient fractions (the output of the concentration theorem) to full slot polynomials
with the requisite weighted degrees. This is straightforward after clearing denominators,
which only charges the base degrees.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Transition

variable {I : Type} [Fintype I] {m p : ℕ}

private lemma decompose_weight (v : I → ℝ) (e : Exps I m) :
    Finsupp.weight (fun j => v j.1 * (p : ℝ) ^ (j.2.val + 1)) e =
    ∑ i, v i * rowWt p i e := by
  classical
  simp only [rowWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp [mul_ite, mul_left_comm]

variable [Fact p.Prime] {R : Type} [Field R] [Algebra (ZMod p) R]
  {G : Finset R} {D ε : ℝ}

private lemma present
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (d : ℕ) (q : R)
    (hq : ∀ a ∈ cost (ZMod p) G (ε * D), ∃ P, u P = q * a ∧
      (P.totalDegree : ℝ) ≤ d * (ε * D))
    (g : PosPoly I m R) (hg : Typical (ZMod p) G p D ε g)
    {J : Type} (x y : I → J) (z : J → W p (m+1) (PosPoly I m R))
    (hz : ∀ i, W.base (z (x i)) = C (u (X i))) :
    ∃ F : WP J (m+1) (ZMod p),
      (∀ k ∈ F.vars, k.2 = 0 ∨ k.1 ∈ Set.range y) ∧
      waeval z F = C q * aeval (positive (z ∘ y)) g ∧
      ∀ (v : J → ℝ) (_ : ∀ j, 0 ≤ v j) (c : ℝ) (_ : 0 ≤ c) (_ : ∀ i, v (x i) ≤ c),
        Deg (scaledWt p v) (c * (d * (ε * D)) +
          (∑ i, v (y i)) * ((1 + ε) * D)) F := by
  classical
  choose P hP hPd using fun e => hq _ (hg.coeff_mem e)
  let f (j : I × Fin m) : J × Fin (m + 1) := (y j.1, j.2.succ)
  refine ⟨∑ e ∈ g.support, rename (fun i => (x i, 0)) (P e) * rename f (monomial e 1),
    fun k hk => ?_, ?_, fun v hv c hc hvc => Deg.sum fun e he => Deg.mul ?_ ?_⟩
  · obtain ⟨e, -, hk⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hk)
    rcases Finset.mem_union.mp (vars_mul _ _ hk) with hk | hk
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hk)
      exact .inl rfl
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hk)
      exact .inr ⟨_, rfl⟩
  · conv_rhs => rw [g.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := DFunLike.congr_fun
      (aeval_unique ((IsScalarTower.toAlgHom (ZMod p) R (PosPoly I m R)).comp u)) (P e)
    simp [Function.comp_def] at this
    simp [waeval, aeval_rename, Function.comp_def, ← W.base_apply, hz, ← this, hP, f, positive,
      bind₁_monomial, aeval_monomial, Finsupp.prod, mul_assoc]
  · exact (((Deg.total (P e)).scaled hc).rename fun i => by simp [scaledWt, wt, hvc]).mono
      (mul_le_mul_of_nonneg_left (hPd e) hc)
  · refine (Deg.monomial (w := fun j => v (y j.1) * (p : ℝ) ^ (j.2.val + 1)) ?_).rename fun j => ?_
    · rw [decompose_weight (fun i => v (y i)), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv _)
      linarith [(abs_le.mp (hg.wt e (by simpa using he) i)).2]
    · simp [scaledWt, wt, f]

private lemma certificate [DecidableEq I] {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a i, (equations Z (N a) i).totalDegree ≤ b)
    (d D : ℕ) (δ : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ δ) (hε₂ : d * ε ≤ δ)
    (hε₃ : ((d : ℝ) + Fintype.card I) * ε ≤ 1)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (hu : Function.Injective u)
    (l : A → ℕ) (hclear : Clears u G d)
    (hcharts : ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a))
    (L : ℕ) (hL : G.card ≤ L) (hA : Fintype.card A ≤ L) (hl : ∀ a, l a + 1 ≤ L)
    (hi : ImplicitWittTransition) (hc : AtScale I m p D L (moveCost b) ε) :
    HasChartPoly Z N δ m D p := by
  have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
  choose ls hlen hmove hz y hy hpath using fun a =>
    path (Z := Z) (N := N a) hi u G b hb (hd a) (l a) (hcharts a) m D
  obtain ⟨f, hf0, hf, hg⟩ := hc (ZMod p) G hL hA ls (fun a => (hlen a).trans (hl a))
    fun a => hmove a
  choose g hgt hgf using hg
  obtain ⟨q, hq0, hq⟩ := hclear (ε * D) (by positivity)
  obtain ⟨F, -, hF, hFd⟩ := present u d q hq f hf id id (symbolic u m) fun _ => rfl
  have hX : positive (symbolic u m ∘ id) = X := funext fun _ => rfl
  rw [hX, aeval_X_left_apply] at hF
  refine ⟨F, fun h => ?_, ?_, fun a => ?_⟩
  · simp [h, hq0, hf0] at hF
  · refine ((hFd (fun _ => 1) (fun _ => zero_le_one) 1 zero_le_one fun _ => le_rfl).mono_weight
      fun _ => by simp [scaledWt]).mono ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith [mul_le_mul_of_nonneg_right hε₃ D.cast_nonneg]
  obtain ⟨G', hv, hG', hGd⟩ := present u d q hq (g a) (hgt a) Sum.inl Sum.inr
    (Sum.elim (symbolic u m) (y a)) fun _ => rfl
  refine ⟨G', fun i j h => (hv _ h).resolve_right (by simp), ?_, fun i => ?_,
    fun R' _ _ _ x' y' hx hy' => ?_⟩
  · refine (hGd (Sum.elim 1 0) (by simp [Sum.forall]) 1 zero_le_one fun _ => le_rfl).mono ?_
    simp
    linarith [mul_le_mul_of_nonneg_right hε₂ D.cast_nonneg]
  · refine (hGd (fun j => if j = .inr i then 1 else 0) (by simp [apply_ite]) 0 le_rfl
      fun _ => by simp).mono ?_
    simp
    linarith [mul_le_mul_of_nonneg_right hε₁ D.cast_nonneg]
  · refine sub_eq_zero.mp (diff_universal Z (N a) u D F G' (hy a) hu (hz a) ⟨hx, hy'⟩ ?_)
    rw [diff, symbolic_base_eval, symbolic_base_eval, hG', hF, Sum.elim_comp_inr, ← hgf a]
    linear_combination C q * hpath a (g a)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
