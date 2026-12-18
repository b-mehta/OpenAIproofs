module

public import OAI.NumberTheory.EffectiveVojta.Transfer.PolynomialFamilies
public import OAI.NumberTheory.EffectiveVojta.Transfer.JetTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic
public import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianGain
public import OAI.NumberTheory.EffectiveVojta.Transfer.RationalJacobian
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.StandardElements

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.IndependentPerturbations

/-!
# Small perturbations independent over the small field

For each positive standard integer `N`, construct infinitely many
integral elements of height at most `H / N` that are algebraically
independent over the subfield of elements of height `o(H)`.

Choose rationally independent values of a rescaled logarithmic
absolute value at one prime. Each nonzero monomial with coefficients
in the small field then has a distinct value.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

/-- Extra laws used to finish going from integers to rationals. -/
class Finishing (M : ManySortedModel C) [M.Basic] : Prop extends AuxiliaryLaws M where
  exists_st (r : ℝ) : ∃ x : M.R, Limited x ∧ st x = r
  integer {x : M.Z} : Limited (M.ofInt x : M.R) → ∃ z : ℤ, x = z

variable (h : Unlimited H) {N : ℕ} (hN : 0 < N)

def Noise (H : M.R) (N : ℕ) (x : M.Q) : Prop :=
  x ≠ 0 ∧ Whole x ∧ M.height x ≤ H / N

include hN

theorem Noise.modest {x} (hx : Noise H N x) : x ∈ M.modestField .rat h :=
  (Modest.self h.nonneg).of_le (M.height_nonneg _)
    (hx.2.2.trans (div_le_self h.nonneg (Nat.one_le_cast.mpr hN)))

theorem noise [Finishing M] : ∃ u : ℕ → M.Q, (∀ i, Noise H N (u i)) ∧
    AlgebraicIndependent (small h) u := by
  obtain ⟨v, hv, grid⟩ := AuxiliaryLaws.grid (M := M)
  have mod {x} (hx : x ∈ M.modestField .rat h) : Modest H (M.logAbs x v) :=
    hx.of_abs_le ((v.abs_logAbs_rat_le x).trans (le_abs_self _))
  refine exists_independent_of_slopes v.abv (v.isNonarchimedean hv) (M.modestField .rat h)
    (fun a => ?_) (fun x => st (M.logAbs x v / H)) (fun x y e => by simp [logAbs_apply, e])
    (fun a => ?_) (fun x hx y hy hx0 hy0 => ?_) (Noise H N) (neg_lt_zero.2 (inv_pos.2
      (Nat.cast_pos.2 hN))) fun r hr => ?_
  · exact a.2.modest
  · exact (a.2.of_abs_le ((v.abs_logAbs_rat_le _).trans (le_abs_self _))).st_div_eq_zero
  · rw [logAbs_mul hx0 hy0, Cost.add_apply, add_div]
    exact (mod hx).limited_div.st_add (mod hy).limited_div
  obtain ⟨L, hL, hst⟩ := Finishing.exists_st (M := M) (-r)
  have L0 : 0 < L := Limited.lt .zero hL (by simp [hst, hr.2])
  have L1 : L < ((N⁻¹ : ℚ) : M.R) := hL.lt (.ratCast _) (by simpa [hst, neg_lt] using hr.1)
  obtain ⟨x, hx, x0, hxH, hxL⟩ := grid (L * H) (mul_nonneg L0.le h.nonneg)
  have nx : Noise H N x := ⟨x0, hx, hxH.trans (by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using L1.le) h.nonneg)⟩
  refine ⟨x, nx.modest h hN, x0, nx, ?_⟩
  have e : M.logAbs x v / H = -L + (L * H + M.logAbs x v) / H := by
    rw [add_div, mul_div_cancel_right₀ _ h.pos.ne', neg_add_cancel_left]
  have t := ((Limited.of_abs_le (.natCast 1) (by simpa using hxL)).little h).tiny_div
  rw [e, hL.neg.st_add t.limited, st_neg, hst, neg_neg, t.st_eq_zero, add_zero]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.AuxiliaryExpansion

/-!
# Expanding menus with auxiliary coordinates

An expansion uses auxiliaries, modifying old coordinates and introducing new
ones by monomial scalings. Provided the expanded coordinates have room to be
independent (certified by derivations), it gives a new menu and preserves the
logarithmic Jacobians.

For arbitrary proposed auxiliary values, we will achieve the independence
condition by perturbing each of them slightly (multiplicatively by small-height
integers, with height as small a fraction of the scale as desired). See
`Expansion.exists_menu`.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]

open IntermediateField

def Menu.ground (P : Menu h I A) :=
  adjoin (small h) (Set.range (P.y P.base))

/-- An expansion with auxiliary index set `J`, extra options parametrized by `B`.
Auxiliary coordinate `j` of each new chart will be chosen from a common tuple,
times a chart-dependent factor `w` from the ground field.
Old coordinate `i` changes by `n`-th power of the auxiliary coordinate
indexed by `key`. -/
structure Expansion (P : Menu h I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → M.Q
  w_ne (p j) : w p j ≠ 0
  w_mem (p j) : w p j ∈ P.ground
  w_mod (p j) : w p j ∈ M.modestField .rat h

namespace Expansion

variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

def z (t : J → M.Q) (p : A × B) (j : J) : M.Q := e.w p j * t j

def coords (t : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => P.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)

variable {t : J → M.Q}

theorem z_ne (ht : ∀ j, t j ≠ 0) (p j) : e.z t p j ≠ 0 :=
  mul_ne_zero (e.w_ne p j) (ht j)

theorem coords_ne (ht : ∀ j, t j ≠ 0) (p k) : e.coords t p k ≠ 0 := by
  cases k with
  | inl i => exact mul_ne_zero (P.y_ne _ _) (zpow_ne_zero _ (e.z_ne ht p _))
  | inr j => exact e.z_ne ht p j

private theorem coords_mod (ht : ∀ j, t j ∈ M.modestField .rat h) (p k) :
    e.coords t p k ∈ M.modestField .rat h := by
  have hz (j) : e.z t p j ∈ M.modestField .rat h := mul_mem (e.w_mod p j) (ht j)
  cases k with
  | inl i => exact mul_mem (P.modest _ _) (zpow_mem (hz _) _)
  | inr j => exact hz j

private theorem generates (ht : ∀ j, t j ≠ 0) (b : B) (p k) :
    e.coords t p k ∈ adjoin (small h) (Set.range (e.coords t (P.base, b))) := by
  let a := (P.base, b)
  let F := adjoin (small h) (Set.range (e.coords t a))
  have mem k' : e.coords t a k' ∈ F := subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : e.z t a j ∈ F := mem (.inr j)
  have hF : P.ground ≤ F := by
    rw [Menu.ground, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords, Sum.elim_inl, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at hm
    exact hm
  have ht' j : t j ∈ F := by
    have hm := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, mul_div_cancel_left₀ _ (e.w_ne a j)] at hm
    exact hm
  have hz' j : e.z t p j ∈ F := F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inl i => exact F.mul_mem (hF (P.generates _ _)) (zpow_mem (hz' _) _)
  | inr j => exact hz' j

theorem z_mul (r u : J → M.Q) (p j) : e.z (r * u) p j = e.z r p j * u j :=
  (mul_assoc ..).symm

theorem exists_menu [Finishing M] [Fintype J] [DecidableEq J]
    [Nonempty B] [Finite B] [Finite A]
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    {N : ℕ} (hN : 0 < N) :
    ∃ (u : J → M.Q) (P' : Menu h (I ⊕ J) (A × B)), (∀ j, Noise H N (u j)) ∧
      P'.y = e.coords (r * u) ∧ ∀ p, P'.j p = P.j p.1 := by
  obtain ⟨w, hw, hi⟩ := noise h hN
  let S := Set.range (Function.uncurry P.y) ∪ Set.range (Function.uncurry (e.z r))
  have hs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨f, E, h0, hid⟩ := select J hi hs
  let u := w ∘ f
  have ht (j) : (r * u) j ≠ 0 := mul_ne_zero (hr j) (hw (f j)).1
  refine ⟨u, {
    D := Sum.elim P.D E
    y := e.coords (r * u)
    j := fun p => P.j p.1
    base := (P.base, Classical.ofNonempty)
    jacobian := ?_
    j_ne := fun _ => P.j_ne _
    generates := e.generates ht _
    modest := e.coords_mod (fun j => mul_mem (hm j) ((hw _).modest h hN))
  }, fun _ => hw _, rfl, fun _ => rfl⟩
  intro p
  rw [← P.jacobian]
  refine jac_expand _ (P.y_ne _) (e.z_ne ht p) ?_ ?_ _ _
  · intro j i; exact h0 j _ (.inl ⟨(p.1, i), rfl⟩)
  · intro j l
    rw [z_mul, ld_mul _ (e.z_ne hr p l) (show u l ≠ 0 from (hw _).1),
      h0 j (e.z r p l) (.inr ⟨(p, l), rfl⟩), zero_add]
    exact hid j l

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.ExpansionBounds

/-!
# Comparing gain bounds under expansion

The full bound is assumed for the expanded menu (possibly only if integral).
This gives a bound in the original menu if at each place we can choose an
expansion with suitable costs. Integrality and costs may be checked on a
`target` expansion, *before* perturbing for independence.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

/-- Negligible loss after varying the denominator of the error budget. -/
theorem minor_of_error {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H B x : K} (h : Unlimited H) (hB : Modest H B)
    (hx : ∀ n : ℕ, 0 < n → Minor H (x - B / n)) : Minor H x := by
  intro k
  obtain ⟨m, hm⟩ := hB
  let n := 2 * k * m + 1
  have hn : 0 < n := Nat.succ_pos _
  have h1 := hx n hn (2 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 : 2 * k * (B / n) ≤ H := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm H]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h.nonneg
    exact_mod_cast (Nat.le_succ _ : 2 * k * m ≤ n)
  linarith only [h1, h2]

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

private theorem height_zpow_le (x : M.Q) (n : ℤ) :
    M.height (x ^ n) ≤ n.natAbs * M.height x := by
  have hn (k : ℕ) : M.height (x ^ k) ≤ k * M.height x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (M.height_mul_le _ _).trans (add_le_add_left ih _)
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hn n
  | negSucc n => rw [zpow_negSucc, M.height_inv]; exact hn n.succ

namespace Expansion
variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]
variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

private def factor (u : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => u (e.key p i) ^ e.n p i) u

private theorem coords_mul (r u : J → M.Q) (p) :
    e.coords (r * u) p = e.coords r p * e.factor u p := by
  funext k
  cases k with
  | inl i =>
    simp only [coords, factor, Pi.mul_apply, Sum.elim_inl, z_mul, mul_zpow, mul_assoc]
  | inr j => exact e.z_mul ..

private theorem factor_ne {u : J → M.Q} (hu : ∀ j, u j ≠ 0) (p k) :
    e.factor u p k ≠ 0 := by
  cases k with
  | inr j => exact hu j
  | inl i => exact zpow_ne_zero _ (hu _)

/-- Weight of the perturbation effect. -/
private def wt (p : A × B) : I ⊕ J → ℕ :=
  Sum.elim (fun i => (e.n p i).natAbs) (fun _ => 1)

private theorem factor_small {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) (p k) :
    M.height (e.factor u p k) ≤ e.wt p k * (H / N) := by
  cases k with
  | inr j =>
    simp only [wt, Sum.elim_inr, Nat.cast_one, one_mul]
    exact (hu j).2.2
  | inl i =>
    exact (height_zpow_le _ _).trans
      (mul_le_mul_of_nonneg_left (hu _).2.2 (Nat.cast_nonneg _))

variable [Fintype A] [Fintype J] [Fintype B]

private def budget : M.R :=
  ∑ p, ∑ k, 2 * (e.wt p k * H)

private theorem budget_modest : Modest H e.budget :=
  Modest.sum fun _ _ => Modest.sum fun _ _ => (Limited.ofNat 2).mul_modest
    ((Limited.natCast _).mul_modest (Modest.self h.nonneg))

private theorem mean_factors {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) :
    M.mean (∑ p, full (e.factor u p)) ≤ e.budget / N := by
  simp only [mean_sum, budget, Finset.sum_div]
  refine Finset.sum_le_sum fun p _ =>
    (mean_full_le _).trans (Finset.sum_le_sum fun k _ => ?_)
  simp only [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (e.factor_small hu p k) zero_le_two

/-- If `g` can be covered using expansions with the target `r`, its mean
is negligible (upper bound). This uses the full gain bound for genuine
menus obtained by small perturbations. We only need the integrality variant
when all expansion exponents are one. -/
theorem compare [Finishing M] [Nonempty B] {integral : Prop}
    (hb : FullBound h integral)
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    (hi : integral → (∀ p i, e.n p i = 1) ∧ ∀ p k, Whole (e.coords r p k))
    {g : M.Cost .rat}
    (hg : ∀ v, ∃ p : A × B, g v ≤ M.logAbs (P.j p.1) v - full (e.coords r p) v) :
    Minor H (M.mean g) := by
  classical
  refine minor_of_error h e.budget_modest fun N hN => ?_
  obtain ⟨u, P', hu, hy, hj⟩ := e.exists_menu hr hm hN
  have hi' (hi₀ : integral) : P'.Integral := by
    intro p k
    rw [hy, coords_mul]
    refine AuxiliaryLaws.mul ((hi hi₀).2 p k) ?_
    cases k with
    | inl i =>
      rw [factor, Sum.elim_inl, (hi hi₀).1, zpow_one]
      exact (hu _).2.1
    | inr j => exact (hu j).2.1
  let err := ∑ p, full (e.factor u p)
  refine (hb P' hi' (g - err) ?_).of_le ?_
  · intro v
    obtain ⟨p, hp⟩ := hg v
    have hs : full (e.factor u p) ≤ err :=
      Finset.single_le_sum (fun i _ => full_nonneg (e.factor u i)) (Finset.mem_univ p)
    have hc : full (P'.y p) ≤ full (e.coords r p) + err := by
      rw [hy, e.coords_mul]
      exact (full_mul_le _ _ (e.coords_ne hr p) (e.factor_ne (fun j => (hu j).1) p)).trans
        (add_le_add_right hs _)
    have hv := Cost.le_iff.mp hc v
    rw [Cost.add_apply] at hv
    refine ⟨p, ?_⟩
    rw [hj, Cost.sub_apply]
    linarith only [hp, hv]
  · simpa only [mean_sub] using sub_le_sub_left (e.mean_factors hu) (M.mean g)

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.DenominatorClearing

/-!
# Full bound over rationals via denominator expansions

We use all denominators of all menu coordinates as target auxiliaries for a
single expansion. Each local choice of chart takes:

* Its own numerator and denominator coordinates. At each finite place the
  sum of absolute logs for numerator and denominator is the absolute log
  for the original coordinate.
* For all other charts, just one of numerator or denominator per coordinate,
  chosen free at this place.

This yields exactly the original log enhancement (net of the full cost), now
with all integral coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

namespace Denominators

variable [DecidableEq A]

def expand : Expansion P (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then P.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact P.y_ne _ _
    · exact one_ne_zero
  w_mem p j := by
    split
    · exact P.generates _ _
    · exact one_mem _
  w_mod p j := by
    split
    · exact P.modest _ _
    · exact one_mem _

variable (r : A × I → M.Q)

lemma right (p j) :
    (expand P).coords r p (.inr j) =
      if j.1 ≠ p.1 ∧ p.2 j then P.y j.1 j.2 * r j else r j := by
  simp [Expansion.coords, Expansion.z, expand, ite_mul]

lemma own (p i) : (expand P).coords r p (.inr (p.1, i)) = r (p.1, i) := by
  simp [right]

lemma left (p i) :
    (expand P).coords r p (.inl i) = P.y p.1 i * r (p.1, i) := by
  change P.y p.1 i * (expand P).coords r p (.inr (p.1, i)) ^ (1 : ℤ) = _
  rw [zpow_one, own]

lemma pair (v : M.Place .rat) {x d : M.Q} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : M.logAbs d v = -max (M.logAbs x v) 0) :
    |M.logAbs (x * d) v| + |M.logAbs d v| = |M.logAbs x v| := by
  rw [M.logAbs_mul hx hd, Cost.add_apply, he]
  rcases le_total (M.logAbs x v) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]

lemma choice [Fintype A] (v : M.Place .rat) (hr : ∀ j, r j ≠ 0)
    (he : ∀ j, ¬v.IsInf → M.logAbs (r j) v = -max (M.logAbs (P.y j.1 j.2) v) 0)
    (a : A) :
    ∃ b, full ((expand P).coords r (a, b)) v = full (P.y a) v := by
  by_cases hv : v.IsInf
  · exact ⟨default, by rw [full_inf _ hv, full_inf _ hv]⟩
  let b (j : A × I) := decide (0 ≤ M.logAbs (P.y j.1 j.2) v)
  have hz (j : A × I) (hj : j.1 ≠ a) :
      M.logAbs ((expand P).coords r (a, b) (.inr j)) v = 0 := by
    rw [right]
    dsimp only
    by_cases h : 0 ≤ M.logAbs (P.y j.1 j.2) v
    · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, M.logAbs_mul (P.y_ne _ _) (hr _), Cost.add_apply,
        he _ hv, max_eq_left h, add_neg_cancel]
    · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he _ hv,
        max_eq_right (not_le.mp h).le, neg_zero]

  use b
  rw [full_fin _ hv, full_fin _ hv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [left, own]
    exact pair v (P.y_ne _ _) (hr _) (he (a, i) hv)
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')

end Denominators

open Denominators

public theorem fullBound [Finishing M] (hb : FullBound h True) : FullBound h False := by
  classical
  intro I A _ _ _ P _ g hg
  choose r hr hd hm hn he using fun j : A × I => AuxiliaryLaws.den (P.y j.1 j.2)
  refine (expand P).compare hb hr ?_ ?_ ?_
  · intro j
    exact (show Modest H _ from P.modest j.1 j.2).of_le (M.height_nonneg _) (hm j)
  · refine fun _ => ⟨fun _ _ => rfl, fun p k => ?_⟩
    cases k with
    | inl i =>
      rw [left]
      exact hn (p.1, i)
    | inr j =>
      rw [right]
      split
      · exact hn j
      · exact hd j
  · intro v
    obtain ⟨a, ha⟩ := hg v
    obtain ⟨b, eb⟩ := choice P r v hr (fun j => he j v) a
    exact ⟨(a, b), by rwa [eb]⟩

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.ParameterChoice

/-!
# Selecting parameters

At scale `H`, points of height `O(H)`, jets of bounded degree and coefficients
of log size `o(H)`, we will use the transferred estimate. We allow the parameter
`n` to be as large as desired but standard-bounded. Then we can even use an
*unlimited* `c`, essentially by inverting `T` on unlimited arguments, so that

* the jets fit within the coefficient tolerance,
* the avoidance degree is standard-bounded, and
* the avoidances are only needed for log sizes `o(H)`.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u} (M : ManySortedModel C)

class TowerLaws : Prop where
  zero (x : M.R) : tower 0 x = x
  succ (k : M.N) (x : M.R) : tower (k + 1) x = M.exp (tower k x)

def towerLaws : ManySortedModel.Event (fun M : ManySortedModel C => TowerLaws M) := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · intro x; rfl
  · exact fun k x => Function.iterate_succ_apply' Real.exp k x

variable {M} [M.Basic] [TowerLaws M]
variable {H H' B L : M.R}

private theorem tower_limited (k : ℕ) {x : M.R} (hx : Limited x) :
    Limited (tower k x) := by
  induction k with
  | zero => rwa [Nat.cast_zero, TowerLaws.zero]
  | succ k ih =>
    rw [Nat.cast_succ, TowerLaws.succ]
    exact ih.exp

private theorem tower_inverse (k : ℕ) {y : M.R} (hy : Unlimited y) :
    ∃ x, Unlimited x ∧ tower k x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, hy, by rw [Nat.cast_zero, TowerLaws.zero]⟩
  | succ k ih =>
    obtain ⟨x, hx, e⟩ := ih hy.log
    exact ⟨x, hx, by rw [Nat.cast_succ, TowerLaws.succ, e, M.exp_log hy.pos]⟩

/-- Minorization criterion based on our parameter choices.
`H'` is a height bound, `B` a lower threshold for `n`, `L` a jet log size. -/
theorem minor_of_parameters {x : M.R}
    (hH : Unlimited H) (hHH : H ≤ H') (hH' : Modest H H')
    (hB : Limited B) (hL : Little H L)
    (bound : ∀ (n c : M.R) (D : ℕ), 10 ≤ n → B ≤ n → 1 ≤ c →
      T M (n + c) ≤ H' → T M n ≤ D →
      L ≤ H' / T M (n + c) → Little H (H' / c) → x ≤ H' / n) :
    Minor H x := by
  intro k
  have ⟨m, hm⟩ := id hH'
  let n := max (max 10 B) ((k : M.R) * m)
  have n₁ : 10 ≤ n := (le_max_left _ B).trans (le_max_left ..)
  have hn : Limited n :=
    ((Limited.ofNat 10).max hB).max ((Limited.natCast k).mul (Limited.natCast m))

  have eqn : T M = tower ((10 ^ 2 : ℕ) : M.N) := by rw [Nat.cast_pow, Nat.cast_ofNat, T]
  have ⟨D, hD⟩ : Limited (T M n) := eqn ▸ tower_limited (10 ^ 2) hn

  let L' := max L 1
  have L₁ : 1 ≤ L' := le_max_right ..
  have hu : Unlimited (H' / L') := by
    intro t
    rw [lt_div_iff₀ (zero_lt_one.trans_le L₁)]
    exact ((hL.max (Limited.one.little hH)).minor.lt hH.pos t).trans_le hHH
  obtain ⟨z, hz, ez⟩ := tower_inverse (10 ^ 2) hu
  let c := z - n
  have hc : Unlimited c := fun t => lt_sub_iff_add_lt.mpr (hz.gt ((Limited.natCast t).add hn))
  have e : T M (n + c) = H' / L' := by rw [eqn, show n + c = z by dsimp [c]; abel, ez]

  have hx : x ≤ H' / n := by
    refine bound n c D n₁ ((le_max_right 10 B).trans (le_max_left ..)) hc.one_lt.le
      ?_ ((le_abs_self _).trans hD) ?_ ?_
    · rw [e]; exact div_le_self (hH.nonneg.trans hHH) L₁
    · rw [e, div_div_cancel₀ (hH.pos.trans_le hHH).ne']
      exact le_max_left ..
    · rw [div_eq_mul_inv]
      exact hH'.mul_tiny hc.tiny_inv hH.nonneg

  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ ((by norm_num : (0 : M.R) < 10).trans_le n₁), mul_comm H]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hH.nonneg

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.IntegralGainBound

/-!
# Integral menus satisfy the full gain bound

The names and avoidances from external interpretation let us apply the transferred
effective estimate.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable [AuxiliaryLaws M] [Rules M] [DetLaws M] [TowerLaws M] [FullLaws M]
  [Packing M .rat] [Packing M vec] [Packing M mat]

private theorem minor_integral (he : Estimate (T M))
    {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    {h : Unlimited H} (P : Menu h I A) (hi : P.Integral)
    (g : M.Cost .rat)
    (hg : ∀ v, ∃ a, g v = M.logAbs (P.j a) v - full (P.y a) v) :
    Minor H (M.mean g) := by
  have : Nonempty A := ⟨P.base⟩
  let d := Fintype.card I
  let s := Fintype.card A
  let e : I ≃ Fin d := Fintype.equivFin I
  let e' : A ≃ Fin s := Fintype.equivFin A

  -- The generating chart; name the other coordinates.
  let x := P.y P.base
  have hx : jac P.D x ≠ 0 := P.jac_ne P.base
  obtain ⟨B, L, z, hB, hL, hz, hden, hnum⟩ :=
    named e h P.D x (fun p : A × I => P.y p.1 p.2)
      (fun _ => P.generates _ _) (fun _ => P.y_ne _ _)

  -- Choose a height bound and prepare the estimate parameters.
  obtain ⟨⟨a₀, i₀⟩, -, h0⟩ := Finset.exists_max_image _
    (fun p : A × I => M.height (P.y p.1 p.2)) Finset.univ_nonempty
  let H' := max H (M.height (P.y a₀ i₀))
  have hh' : H ≤ H' := le_max_left ..
  have hm : Modest H H' := (Modest.self h.nonneg).max (P.modest _ _)
  have ht (a i) : M.height (P.y a i) ≤ H' :=
    (h0 (a, i) (Finset.mem_univ _)).trans (le_max_right ..)
  refine minor_of_parameters h hh' hm
    ((hB.max (Limited.natCast d)).max (Limited.natCast s)) hL ?_
  intro n c D hn hbn hc hT hD hl ha
  obtain ⟨⟨hB', hd⟩, hs⟩ := (max_le_iff.mp hbn).imp_left max_le_iff.mp

  -- Encode the charts and their dlog matrices.
  let Y := bundle e' fun a => bundle e (P.y a)
  let η := bundle e' fun a => bundle e fun j => bundle e fun i =>
    ld (P.D j) (P.y a i)
  have hdet (a) : det d (η (idx M e' a)) = P.j a := by
    unfold η
    rw [bundle_apply, det_bundle]
    exact P.jacobian a

  -- Apply the estimate.
  refine he d s n c H' D (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
    (by rwa [M.ofNat_natCast]) (by rwa [M.ofNat_natCast])
    hn hc (h.nonneg.trans hh') hT (by rwa [M.ofNat_natCast])
    (bundle e x) (avoidance e h x (independent hx) ha D) ?_
    _ z _ ?_ hz (Rules.mono hden hB' hl)
    Y η ?_ ?_ ?_ g ?_
  · refine all_idx M e fun i => ?_
    rw [bundle_apply]
    exact ⟨hi _ _, ht _ _⟩
  · rw [det_bundle]
    exact det_diff_ne hx
  · refine all_idx M e' fun a => ?_
    rw [hdet]
    exact P.j_ne _
  · refine all_idx M e' fun a => all_idx M e fun i => ?_
    simp only [Y, bundle_apply]
    exact ⟨hi _ _, P.y_ne a i, ht a i⟩
  · refine all_idx M e' fun a => all_idx M e fun i => ?_
    simp only [Y, bundle_apply]
    refine ⟨_, Rules.mono (hnum (a, i)) hB' hl, all_idx M e (fun j => ?_)⟩
    simp only [η, bundle_apply, ld, mul_div_cancel₀ _ (P.y_ne a i),
      Derivation.leibniz, smul_eq_mul]
  · intro v
    obtain ⟨a, ha⟩ := hg v
    refine ⟨idx M e' a, idx_lt M e' a, ?_⟩
    simpa only [Y, hdet, bundle_apply, cost_bundle] using ha

theorem fullBound_integral (he : Estimate (T M)) (h : Unlimited H) :
    FullBound h True := by
  intro I A _ _ _ P hi g hg
  have : Nonempty A := ⟨P.base⟩
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    -- In zero dimensions this is trivial.
    have g0 : g ≤ 0 := Cost.le_iff.mpr fun v => by
      obtain ⟨a, ha⟩ := hg v
      rw [← P.jacobian a, jac, Matrix.det_isEmpty, M.logAbs_one (K := .rat)] at ha
      exact ha.trans (sub_le_self _ ((Cost.nonneg_iff (M := M) (K := .rat)).mp (full_nonneg _) v))
    exact .of_nonpos h.nonneg (by simpa using M.mean_mono g0)
  | inr _ =>
    let z (a) := M.logAbs (P.j a) - full (P.y a)
    let f := Finset.univ.sup' Finset.univ_nonempty z
    apply (minor_integral he P (hi trivial) f ?_).of_le
    · apply M.mean_mono
      refine Cost.le_iff.mpr fun v => ?_
      obtain ⟨a, ha⟩ := hg v
      have ha' : g v ≤ z a v := by simpa [z] using ha
      exact ha'.trans (Cost.le_iff.mp (Finset.le_sup' z (Finset.mem_univ a)) v)
    · intro v
      simpa [f, z] using (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a => z a v)).imp (fun _ => And.right)

def fullBoundIntegral (hg : Jacobian.IntegerJacobianBound) : Event (fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory .rat] [AuxiliaryLaws M] {H : M.R} (h : Unlimited H), FullBound h True) := by
  event_upwards [estimate hg, rules, detLaws, towerLaws, fullLaws,
    packing .rat, packing vec, packing mat]
  intro M he hr hd ht hf hp₁ hp₂ hp₃ _ _ _ H h
  have : FullLaws M := hf
  intro I A _ _ _ P
  exact fullBound_integral he h P

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.TruncatedPenalty

/-!
# From full to truncated penalties via an expansion

Choose one auxiliary target to round away all finite-place log terms in shifted
coordinates, up to small error; for the auxiliary coordinate itself we only pay
the one-step penalty (up to small error).
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

namespace Truncate

/-- Given costs `c a` and local eligibility conditions (`d a` nonpositive),
select a cost `f` that pointwise agrees with some eligible `c a`. It matters
that the new cost still belongs to the internal cost space. -/
theorem selectCost {A : Type} [Fintype A] [Nonempty A]
    (c d : A → M.Cost .rat) (hc : ∀ a, 0 ≤ c a)
    (hd : ∀ v, ∃ a, d a v ≤ 0) :
    ∃ f : M.Cost .rat, ∀ v, ∃ a, d a v ≤ 0 ∧ f v = c a v := by
  choose m hm using fun a => M.exists_mask (c a) (d a)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun a => c a - m a), fun v => ?_⟩
  simp only [Cost.sup'_apply, Cost.sub_apply]
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => c a v - m a v)
  rcases le_or_gt (d a v) 0 with h|h
  · exact ⟨a, h, by rw [ha, hm a, ite_eq_right (not_lt.mpr h), sub_zero]⟩
  · obtain ⟨b, hb⟩ := hd v
    refine ⟨b, hb, le_antisymm ?_ ?_⟩
    · rw [ha, hm a, ite_eq_left h, sub_self]
      exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (hc _) v
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ b))
      rw [hm b, ite_eq_right (not_lt.mpr hb), sub_zero]

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

theorem mass [Fintype A] {g : M.Cost .rat}
    (hg : ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v) :
    ∃ f : M.Cost .rat, (∀ v, 0 ≤ f v) ∧ Modest H (M.mean f) ∧
      ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v ∧ f v = full (P.y a) v := by
  have : Nonempty A := ⟨P.base⟩
  let c (a) := full (P.y a)
  have hc (a) : 0 ≤ c a := full_nonneg _
  let d (a) := g - (M.logAbs (P.j a) - penalty (P.y a))
  obtain ⟨f, hf⟩ := selectCost c d hc (by simpa only [d, Cost.sub_apply, sub_nonpos] using hg)
  have hf0 (v) : 0 ≤ f v := by
    obtain ⟨a, -, e⟩ := hf v
    rw [e]
    exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (hc a) v
  refine ⟨f, hf0, ?_, by simpa only [d, c, Cost.sub_apply, sub_nonpos] using hf⟩

  have hle : f ≤ ∑ a, c a := Cost.le_iff.mpr fun v => by
    obtain ⟨a, -, e⟩ := hf v
    rw [e]
    exact Cost.le_iff.mp (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ a)) v
  refine Modest.of_le ?_ (M.mean_nonneg ((Cost.nonneg_iff (M := M) (K := .rat)).mpr hf0))
    (M.mean_mono hle)
  simp only [mean_sum]
  exact Modest.sum fun a _ =>
    Modest.of_le
      (Modest.sum (fun i _ => (Limited.ofNat 2).mul_modest (P.modest a i)))
      (M.mean_nonneg (hc _)) (mean_full_le _)

abbrev box (N : ℕ) := Set.Icc (-(N : ℤ)) N

lemma box_nonempty (N : ℕ) : Nonempty (box N) := ⟨⟨0, by simp, by simp⟩⟩

def expand (N : ℕ) : Expansion P Unit (I → box N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := one_ne_zero
  w_mem _ _ := one_mem _
  w_mod _ _ := one_mem _

lemma move (v : M.Place .rat) {x r : M.Q} (hx : x ≠ 0) (hr : r ≠ 0) (n : ℤ) :
    M.logAbs (x * r ^ n) v = M.logAbs x v + n * M.logAbs r v := by
  rw [M.logAbs_mul hx (zpow_ne_zero _ hr), Cost.add_apply,
    M.logAbs_apply (r ^ n), M.logAbs_apply r, map_zpow₀]
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, M.log_pow]
  | negSucc n =>
      rw [zpow_negSucc, M.log_inv, M.log_pow, Int.cast_negSucc, Nat.cast_succ, neg_mul]

variable [Finishing M] {N : ℕ}

omit [M.NumberFieldTheory .rat] in
/-- Small internal integer coefficients are standard. -/
lemma in_box {n : M.Z} (lo : -(N : M.Z) ≤ n) (hi : n ≤ N) :
    ∃ z : box N, (z.val : M.R) = M.ofInt n := by
  have hl : Limited (M.ofInt n : M.R) := by
    refine (Limited.natCast N).neg.of_le_of_le (Limited.natCast N) ?_ ?_
    · simpa [M.ofInt_neg] using M.ofInt_le.mpr lo
    · simpa using M.ofInt_le.mpr hi
  obtain ⟨z, rfl⟩ := Finishing.integer hl
  rw [← Int.cast_natCast (R := M.Z), ← Int.cast_neg, Int.cast_le] at lo
  rw [← Int.cast_natCast (R := M.Z), Int.cast_le] at hi
  exact ⟨⟨z, lo, hi⟩, (M.ofInt_intCast _).symm⟩

lemma auxiliary (hN : 0 < N) {f : M.Cost .rat} (hf : ∀ v, 0 ≤ f v) :
    ∃ r : M.Q, r ≠ 0 ∧ M.height r ≤ M.mean f ∧
      ∀ v a, f v = full (P.y a) v →
        ∃ b, full ((expand P N).coords (fun _ => r) (a, b)) v ≤
          penalty (P.y a) v + ((Fintype.card I + 1 : M.R) / N) * f v := by
  obtain ⟨r, hr, hh, hs⟩ := AuxiliaryLaws.rounding f hf N (Nat.cast_pos.mpr hN)
  simp only [ofInt_natCast] at hs
  refine ⟨r, hr, hh, fun v a he => ?_⟩
  by_cases hv : v.IsInf
  · have : Nonempty (box N) := box_nonempty N
    refine ⟨Classical.ofNonempty, ?_⟩
    rw [full_inf _ hv, he, full_inf _ hv, mul_zero, add_zero]
    exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (penalty_nonneg _) v

  obtain ⟨h1, h2, h3⟩ := hs v hv
  have hd : |M.logAbs r v| ≤ penalty (P.y a) v + f v / N := by
    rw [penalty_apply _ v]
    split
    · rename_i hz
      simp [full_fin _ hv, hz] at he
      simpa [he] using h1
    · exact h2

  have shift (i : I) : ∃ z : box N, |M.logAbs (P.y a i * r ^ z.val) v| ≤ f v / N := by
    have hi : |M.logAbs (P.y a i) v| ≤ f v := by
      rw [he, full_fin _ hv]
      exact Finset.single_le_sum (f := fun i => |M.logAbs (P.y a i) v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨n, hlo, hhi, hn⟩ := h3 _ hi
    obtain ⟨z, ez⟩ := in_box hlo hhi
    exact ⟨z, by rwa [move v (P.y_ne _ _) hr, ez]⟩
  choose b hb using shift
  refine ⟨b, ?_⟩
  rw [full_fin _ hv, Fintype.sum_sum_type]
  simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
    Fintype.sum_unique]
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hb i)) hd).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Truncate

open Truncate
variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]

/-- Mean gain bound with one-step penalty. -/
public theorem truncated [Finishing M] [Fintype A] (hb : FullBound h False) (P : Menu h I A)
    (g : M.Cost .rat)
    (hg : ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v) :
    Minor H (M.mean g) := by
  obtain ⟨f, hf, hm, he⟩ := mass P hg
  let C₀ : M.R := Fintype.card I + 1
  have hC : Limited C₀ := (Limited.natCast _).add Limited.one
  refine minor_of_error h (hC.mul_modest hm) fun N hN => ?_
  obtain ⟨r, hr, hh, hs⟩ := auxiliary P hN hf
  have : Nonempty (box N) := box_nonempty _
  have ev : Minor H (M.mean (g - (C₀ / N) • f)) := by
    refine (expand P N).compare hb (r := fun _ => r)
      (fun _ => hr) (fun _ => hm.of_le (M.height_nonneg _) hh) False.elim ?_
    intro v
    obtain ⟨a, ha, ea⟩ := he v
    obtain ⟨b, hcost⟩ := hs v a ea
    refine ⟨(a, b), ?_⟩
    rw [Cost.sub_apply, Cost.smul_apply]
    change _ ≤ M.logAbs (P.j a) v - _
    unfold C₀
    linarith only [ha, hcost]
  simpa only [mean_sub, mean_smul, div_mul_eq_mul_div] using ev

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end

end

/-!
# From the integer estimate to the rational logarithmic Jacobian bound

Clear denominators in the integral estimate and apply an auxiliary
expansion to pass from the full penalty to the one-step penalty.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel Rational

universe u

variable {C : Type u}

theorem Rational.of_integral {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] [Finishing M]
    (hb : ∀ {H : M.R} (h : Unlimited H), FullBound h True) :
    RationalLogJacobianBound M := by
  intro H h k E _ _ _ _ φ hk hm I _ _ x hx hi hg b A _ _ y J hJ hn
  have heq : J = _ := funext hJ
  subst J
  obtain ⟨D, hd⟩ := det_directions φ (small h) hk hg hi b
  let y' (a : Option A) := a.elim x y
  let P : Menu h I (Option A) := {
    D := D
    y := fun a i => φ (y' a i)
    j := fun a => φ (b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y' a i)))
    base := none
    jacobian := fun a => (hd (y' a)).symm
    j_ne := fun a => by
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hn a
    generates := fun _ _ => generated φ (small h) hk hg _
    modest := fun _ _ => hm _
  }
  refine truncated (fullBound (hb h)) P _ (fun v => ?_)
  obtain ⟨a, e⟩ := exists_chart (φ ∘ (fun a => b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y a i))))
    (fun a i => φ (y a i)) v
  exact ⟨some a, e.le⟩

/-- The rational logarithmic Jacobian bound, as a model event,
from the effective integer estimate. -/
def rationalLogJacobianBound (hg : Jacobian.IntegerJacobianBound) :
    Event (fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory .rat], RationalLogJacobianBound M) := by
  event_upwards [fullBoundIntegral hg, auxiliaryLaws, exists_st C, exists_intCast_of_limited C]
  intro M hb ha hr hz _ _
  have : Finishing M := { toAuxiliaryLaws := ha, exists_st := hr, integer := hz }
  exact Rational.of_integral (fun h => hb h)

end OAI.NumberTheory.EffectiveVojta.Transfer
