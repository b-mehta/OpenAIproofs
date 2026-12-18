module

public import OAI.NumberTheory.Beal.Gauss.PolynomialFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Gauss.Coefficients
public import OAI.NumberTheory.Beal.Gauss.Core
public import OAI.NumberTheory.Beal.Gauss.Integral
public import OAI.NumberTheory.Beal.Gauss.Lift
public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Layout
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Gauss.TensorTrials
public import OAI.NumberTheory.Beal.Cone.Batch
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion

section
-- merged from OAI.NumberTheory.Beal.Gauss.Sign

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]

def signed {R : Type} [Neg R] (s : ν → Bool) (z : ν → R) : ν → R :=
  fun j => if s j then -z j else z j

section
variable (s : ν → Bool)
open MvPolynomial

private def reflect : MvPolynomial ν A →+* MvPolynomial ν A :=
  eval₂Hom C (signed s MvPolynomial.X)

private theorem reflect_eval (e : A →+* B) (z : ν → B) (f : MvPolynomial ν A) :
    eval₂Hom e z (reflect s f) = eval₂Hom e (signed s z) f := by
  apply DFunLike.congr_fun (f := (eval₂Hom e z).comp (reflect s)) _ f
  apply MvPolynomial.ringHom_ext
  · simp [reflect]
  · intro j
    cases h : s j <;> simp [reflect, signed, h]

private theorem reflect_twice (P : X → MvPolynomial ν A) :
    reflect s ∘ reflect s ∘ P = P := by
  have : (reflect (A := A) s).comp (reflect s) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp [reflect]
    · intro j
      cases h : s j <;> simp [reflect, signed, h]
  funext x
  exact DFunLike.congr_fun this (P x)

private theorem reflect_int {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) :
    reflect s f ∈ intPoly ν A := by
  rw [reflect, expand le_rfl]
  refine (intPoly ν A).sum_mem fun d _ => (intPoly ν A).mul_mem ?_
    (intPoly_C (intPoly_coeff hf _))
  refine (intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem ?_ _
  unfold signed
  split
  · exact (intPoly ν A).neg_mem (intPoly_X _)
  · exact intPoly_X _

variable {P : X → MvPolynomial ν A}

private theorem reflect_ne (hP : P ≠ 0) : reflect s ∘ P ≠ 0 := by
  intro h
  exact hP (by rw [← reflect_twice s P, h]; funext; exact map_zero _)

variable [Finite X] [Finite ν] {a : Arena A B} {p : PriceAt B}
    (hg : Good a p) (L : Layout Plane X) (w : ν → ℝ)
include hg

private theorem reflect_le (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w ≤ poly a p L P w := by
  have e : a.eval w ∘ reflect s ∘ P =
      eval₂Hom a.emb (signed s (a.x w)) ∘ P := funext fun _ => reflect_eval ..
  rw [poly, e]
  have hd : Dominates a p a p := by intro _ _ _ _ _; exact le_rfl
  apply hd.eval hg L hi
  · intro j
    cases h : s j <;> simp [signed, h, hg.generic.av_x]
  · rw [← e]; exact eval_ne (hg.inj _) (reflect_ne s hP)

private theorem reflect_eq (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w = poly a p L P w := by
  apply le_antisymm (reflect_le s hg L w hP hi)
  simpa only [reflect_twice] using reflect_le s hg L w (reflect_ne s hP)
    (fun x => reflect_int s (hi x))
end

variable [Fintype X] {J : Type} [Fintype J] {i : K →+* A}

def SignArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) (sign : J → ν → Bool) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    ∏ j, anorm σ (signed (sign j) z) P ≤ Real.exp (Fintype.card J * M (σ.comp i))

theorem Core.pf_sign [Finite ν] [Nonempty J] {S : System i} (hs : Core S)
    (L : Layout Plane X) {P : X → MvPolynomial ν A}
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    {d : Params K ν} {M} {sign : J → ν → Bool} (ha : SignArch i P d.radius M sign) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  classical
  let R (j) := reflect (sign j) ∘ P
  let Q := tpi R
  let L' := Layout.pi (fun _ : J => L)
  have harch : PolyArch i Q d.radius (fun σ => Fintype.card J * M σ) := by
    intro σ z hz
    unfold Q
    rw [anorm_tpi]
    simpa only [R, anorm, Function.comp_apply, reflect_eval] using ha σ z hz
  have hne : Q ≠ 0 := by
    have hx (j) := Function.ne_iff.mp (show R j ≠ 0 from reflect_ne _ hP)
    choose x hx using hx
    exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun j _ => hx j⟩
  have hmul (p) (hg : Good S.arena p) (w) :
      S.polyProf L' Q p w = Fintype.card J * S.polyProf L P p w := by
    have e : S.arena.eval w ∘ Q = tpi (fun j => S.arena.eval w ∘ R j) := by
      funext x; simp [Q, tpi]
    rw [System.polyProf, poly, e,
      p.price.real_tpi _ (fun j => eval_ne (hg.inj _) (reflect_ne (sign j) hP))]
    change ∑ j, poly S.arena p L (reflect (sign j) ∘ P) w = _
    simp [reflect_eq _ hg L w hP hi, System.polyProf]
  have hq := hs.pf_poly L' hne
    (fun _ => (intPoly ν A).prod_mem fun _ _ => reflect_int _ (hi _)) harch
  refine hq.transfer hs (by positivity) (hs.bounded_poly _) (hs.bounded_poly _) ?_
  intro p hg w
  rw [hmul p hg, hmul _ hs.cold_good, mul_sub]

end OAI.NumberTheory.Beal.Gauss
end
end

end

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone
open scoped BigOperators

variable {A K ν X : Type} [Field A] [Field K] {T : Trial A ν X}
    {i : K →+* A} {n : ℕ} {s : Finset (Fin n → X)}
    [Fintype X] [Nonempty X]

private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs

@[expose] def Typical (s : Finset (Fin n → X)) (ε : ℝ) :=
  ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    ∑ j, f (w j) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)

private theorem batch_bound (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : ν → ℂ) {ε : ℝ} (hs : Typical s ε)
    (b : X → ℝ) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (T.gears.coeff x k)‖ ≤ Real.exp (b x)) :
    anorm σ z (T.batchTape R r s).total ≤
      Real.exp (n * T.dim + n * (1+ε) * 𝔼 x, b x) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  obtain ⟨k,hk⟩ := T.gears_unit
  have hb0 (x) : 0 ≤ b x := by
    have h := hb x k
    rwa [hk, map_one, norm_one, Real.one_le_exp_iff] at h
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((T.batchTape R r s).total a)‖ = 0 := by
    suffices (T.batchTape R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := T.listen R r) T.gears a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [anorm, ← Finset.sum_subset (Finset.subset_univ D) outside, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
  have e : (T.batchTape R r s).total (enc (⟨w,hw⟩,q)) = ∏ j, T.gears.coeff (w j) (q j) :=
    Fam.total_batch_encode T.gears (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact hs w hw b hb0

theorem Arch.batch (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    {J : Type} [Fintype J] {sign : J → ν → Bool} {ρ M}
    (h : T.Arch i ρ M sign) {ε : ℝ} (hε : 0 < ε) (hs : Typical s ε) :
    SignArch i (T.batchTape R r s).total ρ
      (fun σ => n * ((1+ε) * M σ + T.dim)) sign := by
  intro σ z hz
  obtain ⟨b,hb,hm⟩ := h σ z hz
  have hk (j : J) (x) (k) :
      ‖MvPolynomial.eval₂Hom σ (signed (sign j) z) (T.gears.coeff x k)‖ ≤ Real.exp (b j x) := by
    change ‖MvPolynomial.eval₂Hom σ _ (∏ l, T.coeff l (k l) x)‖ ≤ _
    rw [map_prod, norm_prod]
    exact hb j x k
  apply (Finset.prod_le_prod₀ (fun _ _ => anorm_nonneg ..)
    (fun j _ => batch_bound R r _ _ hs (b j) (hk j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.card_mul_expect, Finset.card_univ]
  grw [hm]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Beal.Gauss.Trial
