module

public import OAI.NumberTheory.ABC.Zero.Tangent
import Mathlib.Data.Set.Finite.List
import OAI.NumberTheory.ABC.Effective.Line.Tangent
import OAI.NumberTheory.ABC.Witt.Bounds
public import OAI.NumberTheory.ABC.Effective.Line.ValuationBounds
import OAI.NumberTheory.ABC.Witt.WeightsBasic

section
-- merged from OAI.NumberTheory.ABC.Effective.Line.TangentSupport

public section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {a f : WP σ s K} {k : Fin s}

variable (p) in
/-- Lower element at level `k`. -/
@[expose] def Lower (k : Fin s) (a : WP σ s K) : Prop :=
  ∀ i, D p i k a = 0

theorem Lower.zero : Lower (σ := σ) (K := K) p k 0 := fun _ => map_zero _

theorem Lower.one : Lower (σ := σ) (K := K) p k 1 := fun _ => Derivation.map_one_eq_zero _

theorem Lower.neg (ha : Lower p k a) : Lower p k (-a) :=
  fun i => by rw [map_neg, ha, neg_zero]

theorem Lower.tangent (ha : Lower p k a) (i : σ) (j : Fin s) :
    Lower p k (D p i j a) :=
  fun i' => by rw [commute_D, ha, map_zero]

variable (p) in
/-- Compose tangent derivatives at a fixed level. -/
def word (k : Fin s) : List σ → (WP σ s K →ₗ[K] WP σ s K)
  | [] => LinearMap.id
  | i :: w => (D p i k).toLinearMap.comp (word k w)

theorem word_nil : word p k [] f = f := by rw [word]; rfl

theorem word_cons (i : σ) (w : List σ) :
    word p k (i :: w) f = D p i k (word p k w f) := by rw [word]; rfl

theorem Lower.word_mul (ha : Lower p k a) (w : List σ) :
    word p k w (a * f) = a * word p k w f := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i w ih =>
    rw [word_cons, word_cons, ih, Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

theorem word_tangent (i : σ) (j : Fin s) (w : List σ) :
    word p k w (D p i j f) = D p i j (word p k w f) := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i' w ih => rw [word_cons, word_cons, ih, commute_D]

variable (p) in
/-- Support bound for tangent derivatives at a fixed level. -/
@[expose] def Supported (k : Fin s) (T : Finset (List σ)) (f : WP σ s K) : Prop :=
  ∀ w ∉ T, word p k w f = 0

theorem Supported.terminal {T : Finset (List σ)} (hs : Supported p k T f)
    (P : WP σ s K → Prop) (h0 : ¬P 0) (hf : P f) :
    ∃ w ∈ T, P (word p k w f) ∧ ∀ i, ¬ P (D p i k (word p k w f)) := by
  classical
  have mem (w : List σ) (hw : P (word p k w f)) : w ∈ T := by
    by_contra hn
    rw [hs w hn] at hw
    exact h0 hw
  let S := T.filter (fun w => P (word p k w f))
  have hS (w : List σ) : w ∈ S ↔ P (word p k w f) :=
    Finset.mem_filter.trans (and_iff_right_of_imp (mem w))
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image List.length
    ⟨[], (hS []).mpr (by rwa [word_nil])⟩
  rw [hS] at hw
  refine ⟨w, mem w hw, hw, fun i => ?_⟩
  rw [← word_cons]
  intro hn
  have := hmax (i :: w) ((hS _).mpr hn)
  simp at this

theorem Supported.top {T : Finset (List σ)} (hs : Supported p k T f) (h : f ≠ 0) :
    ∃ w ∈ T, word p k w f ≠ 0 ∧ Lower p k (word p k w f) := by
  simpa only [not_not, ne_eq, Lower] using hs.terminal (· ≠ 0) (not_not_intro rfl) h

variable {d : ℝ}

theorem deg_tangent' (hd : Deg (wt p) d f) (i : σ) (k : Fin s) :
    Deg (wt p) d (D p i k f) :=
  (D_degree p hd i k).mono (sub_le_self _ (by positivity))

theorem deg_word (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) (d - w.length * (p : ℝ) ^ k.val) (word p k w f) := by
  induction w with
  | nil => simpa [word_nil]
  | cons i w ih =>
    rw [word_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i k

theorem deg_word' (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) d (word p k w f) :=
  (deg_word hd w).mono (sub_le_self _ (by positivity))

/-- Standard support bound at degree `L * p^k`. -/
def words (σ : Type) [Finite σ] (L : ℕ) : Finset (List σ) :=
  (List.finite_length_le σ L).toFinset

theorem mem_words [Finite σ] {L : ℕ} {w : List σ} :
    w ∈ words σ L ↔ w.length ≤ L := by
  simp [words]

theorem supported [Finite σ] {L : ℕ} (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) :
    Supported p k (words σ L) f := by
  intro w hw
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (deg_word hd w)
  rw [sub_neg]
  gcongr
  simpa [mem_words] using hw

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end

end

section
-- merged from OAI.NumberTheory.ABC.Effective.Line.Saturation

/-!
# Saturation and a determinant step

Here and in the upper-level argument let:

* `j`, `k` be two levels; eventually `k = j + 1`;
* `δ` be a fixed tangent derivative at level `j`;
* `v = μ s` be the ordinary log norm;
* `v⁺ = μ j` be the enlarged log norm at level `j`, so `δ` is
  non-expansive in `v⁺`;
* "lower" mean killed by all tangent derivatives at level `k`.

Make explicit a saturation under `δ` and certain linear operations;
we'll prove that it preserves a `v` bound up to a small error. This is
important because using the crude `v` estimate on each differentiation
separately would cost too much in total.

Key algebraic step: if `L` is a word at `k` and `Lf` nonzero lower, and
`h` is in the saturation of `f`, then

`(Lf) h - (Lh) f`

is in the saturation of

`(Lf) (δf) - δ(Lf) f`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v⁺" => g.μ j.val
local notation "δ" => D p i j

variable (g j k i f) in
/-- Syntactic saturation under the derivative and linear combinations with lower
coefficients (quotients with common denominator allowed
provided the result is polynomial) that have `v⁺ ≤ 0`. -/
inductive Sat : WP σ s K → Prop
  | self : Sat f
  | tangent {x} : Sat x → Sat (δ x)
  | combine {u b c x y z} :
      Sat x → Sat y →
      Lower p k u → Lower p k b → Lower p k c →
      u ≠ 0 → v⁺ b ≤ v⁺ u → v⁺ c ≤ v⁺ u → u * z = b * x + c * y →
      Sat z

namespace Sat

theorem zero : Sat g j k i f 0 :=
  combine self self Lower.one Lower.zero Lower.zero one_ne_zero
    (by simp) (by simp) (by simp)

theorem add {x y} (hx : Sat g j k i f x) (hy : Sat g j k i f y) :
    Sat g j k i f (x + y) :=
  combine hx hy Lower.one Lower.one Lower.one one_ne_zero le_rfl le_rfl (by simp)

theorem iterate (n : ℕ) : Sat g j k i f (δ^[n] f) := by
  induction n with
  | zero => exact self
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.tangent

theorem plus (hh : Sat g j k i f h) : v⁺ h ≤ v⁺ f := by
  induction hh with
  | self => exact le_rfl
  | tangent _ ih => exact (g.free i j _).trans ih
  | combine _ _ _ _ _ hu hb hc he ih₁ ih₂ =>
    apply WithBot.le_of_add_le_add_left (v⁺.ne_bot hu)
    rw [← v⁺.map_mul, he]
    exact v⁺.map_add_le (by rw [v⁺.map_mul]; exact add_le_add hb ih₁)
      (by rw [v⁺.map_mul]; exact add_le_add hc ih₂)

theorem eq_zero (hh : Sat g j k i f h) (hf : f = 0) : h = 0 :=
  v⁺.eq_bot_iff.mp (bot_unique (hh.plus.trans_eq (by rw [hf, v⁺.map_zero])))

theorem on_word (hh : Sat g j k i f h) (w : List σ) :
    Sat g j k i (word p k w f) (word p k w h) := by
  induction hh with
  | self => exact self
  | tangent _ ih => rw [word_tangent]; exact ih.tangent
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    rw [← hlu.word_mul, he, map_add, hlb.word_mul, hlc.word_mul]

theorem lower (hh : Sat g j k i f h) (hf : Lower p k f) : Lower p k h := by
  intro i'
  have hx := hh.on_word [i']
  simp only [word_cons, word_nil] at hx
  exact hx.eq_zero (hf i')

variable {w : List σ}
local notation "L" => word p k w

/-- Cross elimination at a leading tangent derivative.

Write `a = Lf`, `G = a δf - (δa) f`, `T(h) = a h - (Lh) f`.
In the tangent step,

`T(δh) = δT(h) + ((Lh) G - (δa) T(h))/a`.

That correction is allowed since `Lh` is lower with `v⁺(Lh) ≤ v⁺(a)`,
and similarly for `δa`. -/
theorem eliminate (hh : Sat g j k i f h) (ha : Lower p k (L f)) (hne : L f ≠ 0) :
    Sat g j k i (L f * δ f - δ (L f) * f) (L f * h - L h * f) := by
  induction hh with
  | self => rw [sub_self]; exact zero
  | @tangent h hh ih =>
    rw [word_tangent, ← add_sub_cancel (δ (L f * h - L h * f)) (L f * δ h - δ (L h) * f)]
    have hb := hh.on_word w
    refine ih.tangent.add (combine self ih ha (hb.lower ha) (ha.tangent i j).neg hne
      hb.plus (by rw [v⁺.map_neg]; exact g.free i j _) ?_)
    rw [map_sub, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    have hL := congrArg L he
    rw [hlu.word_mul, map_add, hlb.word_mul, hlc.word_mul] at hL
    linear_combination L f * he - f * hL

end Sat
end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end

end

/-!
# The upper-level induction step

Assuming the log norm estimates for lower polynomials at suitable scale,
show saturation has small cost even in the ordinary log norm, by induction
on the number of words. Since iterating `δ` advances to level `k`, this
controls every level-`k` tangent derivative.

A final application to terminal words achieves both log norm estimates at level `k`.
-/

public section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {a f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v" => g.μ s
local notation "v⁺" => g.μ j.val
local notation "δ" => D p i j

variable {c : WithBot Γ} {d : ℝ}

variable (g j k) in
/-- Estimates needed on lower elements, up to degree `d`, with error `c` at
least the cost of differentiation `δ`. -/
structure Stable (d : ℝ) (c : WithBot Γ) : Prop where
  cheap : (M * p ^ j.val) • g.t ≤ c
  lower {a : WP σ s K} (ha : Lower p k a) (hd : Deg (wt p) d a) (hne : a ≠ 0) :
    max 0 (v⁺ a) ≤ v a + c

theorem Stable.mono (st : Stable g j k d c) {d' : ℝ} (hle : d' ≤ d) :
    Stable g j k d' c :=
  ⟨st.cheap, fun ha hd => st.lower ha (hd.mono hle)⟩

theorem Stable.nonneg (st : Stable g j k d c) : 0 ≤ c :=
  le_trans (nsmul_nonneg g.nonneg _) st.cheap

variable {T : Finset (List σ)} {w : List σ}

open scoped Classical in
variable (i j) in
theorem Supported.erase (hs : Supported p k T f) (ha : Lower p k a)
    (hw : word p k w f = a) :
    Supported p k (T.erase w) (a * δ f - δ a * f) := by
  intro l hl
  rw [map_sub, ha.word_mul, word_tangent, (ha.tangent i j).word_mul]
  by_cases he : l = w
  · rw [he, hw, mul_comm, sub_self]
  · rw [hs l (fun hl' => hl (Finset.mem_erase.mpr ⟨he, hl'⟩))]
    simp

/-- Paying at most `c` per word, the ordinary norm is preserved by saturation. -/
theorem Sat.bound (hh : Sat g j k i f h) (hs : Supported p k T f)
    (hd0 : 0 ≤ d) (hf : Deg (wt p) d f) (st : Stable g j k (2 ^ T.card * d) c) :
    v h ≤ v f + T.card • c := by
  classical
  induction T using Finset.strongInductionOn generalizing d f h with
  | _ T ih =>
    by_cases hz : f = 0
    · rw [hh.eq_zero hz, (v).map_zero]
      exact bot_le
    obtain ⟨w, hw, hne, ha⟩ := hs.top hz
    let a := word p k w f
    let b := word p k w h
    let z := a * δ f - δ a * f
    have hda : Deg (wt p) d a := deg_word' hf w
    have hdz : Deg (wt p) (d + d) z :=
      (hda.mul (deg_tangent' hf i j)).sub ((deg_tangent' hda i j).mul hf)
    have he : v (a * h - b * f) ≤ v z + (T.erase w).card • c := by
      apply ih _ (Finset.erase_ssubset hw) (hh.eliminate ha hne) (hs.erase j i ha rfl)
        (add_nonneg hd0 hd0) hdz
      rwa [← two_mul, ← mul_assoc, ← pow_succ, Finset.card_erase_add_one hw]
    have hpow : d ≤ 2 ^ T.card * d := le_mul_of_one_le_left hd0 (one_le_pow₀ (by norm_num))
    have hba : v b ≤ v a + c := calc
      _ ≤ v⁺ b := g.enlarge j b
      _ ≤ v⁺ a := (hh.on_word w).plus
      _ ≤ _ := (le_max_right ..).trans ((st.mono hpow).lower ha hda hne)
    have cheap (x) : v (δ x) ≤ v x + c :=
      (g.tangent i j x).trans (add_le_add le_rfl st.cheap)
    have hvz : v z ≤ v a + (v f + c) := by
      apply (v).map_sub_le
      · rw [(v).map_mul]
        exact add_le_add le_rfl (cheap f)
      · rw [(v).map_mul, add_comm (v f), ← add_assoc]
        exact add_le_add (cheap a) le_rfl
    change a ≠ 0 at hne
    apply WithBot.le_of_add_le_add_left ((v).ne_bot hne)
    rw [← (v).map_mul, ← Finset.card_erase_add_one hw, succ_nsmul',
      ← sub_add_cancel (a * h) (b * f)]
    apply (v).map_add_le
    · rw [← add_assoc (v f), ← add_assoc]
      exact he.trans (add_le_add hvz le_rfl)
    · rw [(v).map_mul, add_comm (v f), ← add_assoc]
      exact add_le_add (hba.trans (add_le_add le_rfl
        (le_add_of_nonneg_right (nsmul_nonneg st.nonneg _)))) le_rfl

variable {L : ℕ} [Finite σ] [CharP K p]
local notation "N" => Finset.card (words σ L)
local notation "S" => (p : ℝ) ^ k.val

/-- Each application of a level-`k` tangent now costs at most `N • c`.
Here is where iterating `p` times to advance one slot is crucial. -/
theorem Stable.word_bound (hj : k.val = j.val + 1) (hd : Deg (wt p) (L * S) f)
    (st : Stable g j k (2 ^ N * (L * S)) c) (l : List σ) :
    v (word p k l f) ≤ v f + (l.length * N) • c := by
  induction l with
  | nil => simp [word_nil]
  | cons i l ih =>
    have hx := deg_word' (k := k) hd l
    rw [word_cons, ← iterate_D p i j k hj, List.length_cons, add_mul,
      one_mul, add_smul, ← add_assoc]
    exact ((Sat.iterate p).bound (supported hx) (by positivity) hx st).trans
      (add_le_add ih le_rfl)

/-- Upper-level step.

* Lower bound: choose a last nonzero tangent derivative. By the lower
  polynomial estimate, its log norm isn't much below zero.
* Comparison: choose a last tangent derivative that preserves the
  enlarged log norm (at level `k`, not `j`). By `Data.recover`, that
  derivative no longer benefits from the enlargement.

In both cases apply the cost bound in the ordinary log norm for the
chosen derivative. -/
theorem Stable.advance (hj : k.val = j.val + 1) (hL : L < p)
    (st : Stable g j k (2 ^ N * (L * S)) c)
    (hf : f ≠ 0) (hd : Deg (wt p) (L * S) f) :
    max 0 (g.μ k.val f) ≤ v f + (L * N + 1) • c := by
  rw [succ_nsmul, ← add_assoc]
  have cost {l : List σ} (hl : l ∈ words σ L) :
      v (word p k l f) ≤ v f + (L * N) • c :=
    (st.word_bound hj hd l).trans (add_le_add le_rfl
      (nsmul_le_nsmul_left st.nonneg (Nat.mul_le_mul_right _ (mem_words.mp hl))))
  refine max_le ?_ ?_
  · obtain ⟨l, hl, hne, hlo⟩ := (supported hd).top hf
    have st' := st.mono (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    exact le_trans ((le_max_left ..).trans (st'.lower hlo (deg_word' hd l) hne))
      (add_le_add (cost hl) le_rfl)
  · obtain ⟨l, hl, hpres, hlast⟩ := (supported hd).terminal
      (fun x => g.μ k.val f ≤ g.μ k.val x) (by simpa using hf) le_rfl
    apply hpres.trans
    refine le_trans ?_ ((cost hl).trans (le_add_of_nonneg_right st.nonneg))
    by_contra! h
    obtain ⟨i, hi⟩ := g.recover k hL (deg_word' hd l) h
    exact hlast i (hpres.trans hi)

end OAI.NumberTheory.ABC.Effective.Line.Valued
