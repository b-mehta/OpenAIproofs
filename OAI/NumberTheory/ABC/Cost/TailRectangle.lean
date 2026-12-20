module

public import OAI.NumberTheory.ABC.Cost.Tail
public import OAI.NumberTheory.ABC.Cost.TailSplit
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import OAI.NumberTheory.ABC.Transport.Core
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
public import OAI.NumberTheory.ABC.Cost.UpperDefs
public import OAI.NumberTheory.ABC.Cost.Scene
import OAI.NumberTheory.ABC.Cost.UpperMatrix
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.ABC.Cost.TailStackRank

/-!
# Rank control for a stacked tail

Linear-algebra lemma for the "Horizontal rank" paragraph of Section 12.1.

There are input and output matrices for each label `i` and channel `j`. Form the
high-discrepancy tail (in the channels) for each label and stack all these tails.
The key point is to bound the rank *of the stack*. Summing bounds for the individual
labels would pay a factor equal to the number of labels, which is enormous.

Suppose each discrepancy (difference of input and output) is a sum of two errors:
* A "common" error of low rank even after stacking labels.
* A "tiny" error of extremely low rank at each label.

Split each term in the tail using the two errors. Either enough channels use the tiny
error (in which case we can afford to estimate each label separately), or enough channels
use the common error. In the latter case we estimate the tensor product of stacks: our
desired stack of tensor products is a submatrix and thus also satisfies the rank bound.

We use a bound of `2^n * 2^n` on the number of patterns (rather than `3^n`), since
we split at *all* channels, using zero for one of the summands at channels with no
discrepancy. The extra slack does not matter at our scales.

For rank calculus over a field we reuse the `LowRank` and `piKronecker` API in
`Transcendence.MatrixApprox`.
-/

namespace OAI.NumberTheory.ABC.Cost

open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp)

variable {I X Y F : Type} [Field F] {n : ℕ}

/-- Stacking commutes with a finite sum. -/
private theorem vcat_sum {K : Type} (s : Finset K) (A : I → K → Matrix Y X F) :
    vcat (fun i => ∑ k ∈ s, A i k) = ∑ k ∈ s, vcat (fun i => A i k) := by
  ext
  simp only [vcat, Matrix.of_apply, Matrix.sum_apply]

variable [Fintype X]

/-- Summing at most 2^n equal rank bounds. -/
private theorem rank_sum_sets {s : Finset (Finset (Fin n))}
    {A : Finset (Fin n) → Matrix Y X F} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ K ∈ s, LowRank r (A K)) :
    LowRank (2 ^ n * r) (∑ K ∈ s, A K) := by
  apply (LowRank.finset_sum (r := fun _ => r) h).mono
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr
  exact_mod_cast (show s.card ≤ 2 ^ n from by simpa using s.card_le_univ)

variable [Fintype Y]

/-- A bound on each label yields a bound on the stack, paying the number of labels. -/
private theorem rank_vcat [Fintype I] {A : I → Matrix Y X F} {r : ℝ}
    (h : ∀ i, LowRank r (A i)) :
    LowRank (Fintype.card I * r) (vcat A) := by
  classical
  let D : Matrix (X × I) X F := .of fun p x => if p.1 = x then 1 else 0
  have hv : vcat A = (Matrix.blockDiagonal A * D).submatrix Prod.swap id := by
    ext ⟨i, y⟩ x
    simp [vcat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, D]
  rw [hv]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    ((LowRank.blockDiagonal (r := fun _ => r) h).mul_right D).submatrix Prod.swap id

/-- Relative ranks multiply: many small factors give a big saving. -/
private theorem rank_prod {r d : ℝ} (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (A j)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n) (piKronecker A) := by
  have ha (j : Fin n) :
      LowRank ((if j ∈ J then exp d else 1) * Fintype.card X) (A j) := by
    split
    · exact h j ‹_›
    · rw [one_mul]; exact LowRank.width _
  apply (LowRank.piKronecker ha).mono
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hJ hd)) (by positivity)

variable [Fintype I] {r d d' : ℝ}

/-- Product with small *stacked* ranks at some channels. -/
private theorem rank_vcat_prod (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : I → Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => A i j))) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (A i))) := by
  -- The stack of products is a submatrix of the product of stacks:
  -- keep rows with the same label at every channel.
  have eqn : vcat (fun i => piKronecker (A i)) =
      (piKronecker (fun j => vcat (fun i => A i j))).submatrix (fun p j => (p.1, p.2 j)) id :=
    rfl
  rw [eqn]
  exact (rank_prod hd hJ h).submatrix _ _

/-- Rank bound for one split pattern. K selects channels taking the "tiny"
factor T; channels outside K take C, known to obey a common rank bound at J. -/
private theorem rank_piece (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (C T : I → Fin n → Matrix Y X F)
    (hC : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)))
    (hT : ∀ i j, LowRank (exp d' * Fintype.card X) (T i j)) (K : Finset (Fin n)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (K.piecewise (T i) (C i)))) := by
  by_cases hK : r ≤ K.card
  · -- Many tiny errors: pay the number of labels.
    have each (i : I) : LowRank (exp (r * d') * (Fintype.card X : ℝ) ^ n)
        (piKronecker (K.piecewise (T i) (C i))) := by
      apply rank_prod hd' hK
      intro j hj
      simpa [hj] using hT i j
    apply (rank_vcat each).mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (by positivity)
  · -- Many common errors: use the stack rank directly.
    have large : r ≤ (J \ K).card := by
      have : (J.card : ℝ) ≤ (J \ K).card + (K.card : ℝ) := by
        exact_mod_cast (J.card_sdiff_add_card_inter K).symm.le.trans
          (Nat.add_le_add (le_refl _) (card_le_card inter_subset_right))
      linarith only [hJ, this, hK]
    apply rank_vcat_prod hd large
    intro j hj
    simpa [(mem_sdiff.mp hj).2] using hC j (mem_sdiff.mp hj).1

/-- Rank bound for one choice of discrepancy channels J in the expansion
around G. At these channels the factors Δ admit a common + tiny splitting. -/
private theorem rank_outer (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (Δ G : I → Fin n → Matrix Y X F)
    (hsplit : ∀ j, ∃ E E' : I → Matrix Y X F, (∀ i, Δ i j = E i + E' i) ∧
      LowRank (exp d * Fintype.card X) (vcat E) ∧
      ∀ i, LowRank (exp d' * Fintype.card X) (E' i)) :
    LowRank (2 ^ n * (exp (r * d) * (Fintype.card X : ℝ) ^ n))
      (vcat (fun i => piKronecker (J.piecewise (Δ i) (G i)))) := by
  choose E E' hΔ hE hE' using hsplit
  -- Use zero as the tiny summand outside J.
  let C i := J.piecewise (fun j => E j i) (G i)
  let T i := J.piecewise (fun j => E' j i) 0
  have hC (j) (hj : j ∈ J) :
      LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)) := by
    simpa [C, hj] using hE j
  have hT (i j) : LowRank (exp d' * Fintype.card X) (T i j) := by
    by_cases hj : j ∈ J
    · simpa [T, hj] using hE' j i
    · simp only [T, piecewise_eq_of_notMem J _ _ hj, Pi.zero_apply]
      exact LowRank.zero.mono (by positivity)
  have eqn (i) : piKronecker (J.piecewise (Δ i) (G i)) =
      ∑ K : Finset (Fin n), piKronecker (K.piecewise (T i) (C i)) := by
    have : J.piecewise (Δ i) (G i) = T i + C i := by
      funext j
      by_cases hj : j ∈ J <;> simp [hj, C, T, hΔ, add_comm]
    rw [this]
    exact piKroneckerMulti.map_add_univ (T i) (C i)
  rw [funext eqn, vcat_sum]
  exact rank_sum_sets (by positivity)
    (fun K _ => rank_piece hd hd' hcost hJ C T hC hT K)

/-- The stack-rank bound. Here `r` is the threshold between few and many selected
factors (typically half of βn), and `hcost` says why we can afford the number of labels
in the many-tiny-errors case. The overhead `2 * n` absorbs counting the patterns. -/
public theorem HasSplit.rank_stack_tail {β lam κ B : ℝ} (P Q : I → Fin n → Matrix Y X F)
    (hsplit : HasSplit lam κ B (fun i j => P i j - Q i j))
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : Fintype.card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => tail β (P i) (Q i))) := by
  unfold tail
  rw [vcat_sum]
  refine (rank_sum_sets ?_ (fun J hj =>
    rank_outer hd hd' hcost (hr.trans (mem_filter.mp hj).2.le)
      (fun i => P i - Q i) Q hsplit)).mono ?_
  · positivity
  · rw [← mul_assoc, ← mul_assoc, Real.exp_add]
    have h2 : (2 : ℝ)^n ≤ exp n := by
      simpa [← Real.exp_nat_mul] using
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
          (by linarith only [Real.add_one_le_exp 1] : (2 : ℝ) ≤ exp 1) n)
    rw [two_mul (n : ℝ), Real.exp_add]
    gcongr

end OAI.NumberTheory.ABC.Cost

end

section
-- merged from OAI.NumberTheory.ABC.Cost.TailCuts

/-!
# Two matrix ranks of the same tail tensor

Section 12.1, "Horizontal rank" and "Vertical rank".

Rather than a spanning set for the vertical flattening, we use the explicit
factorization of each slice as a transport coefficient times a slice depending
only on label and masks; thus the vertical rank is bounded by
`N * (mMinus * mPlus)^n`. This potentially weaker bound suffices.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

/-! ## Rectangle flattenings -/

section
variable {A L M T F : Type}

/-- Horizontal transmission: left column to right column. -/
@[expose] public def hcut (Z : A × L × M × T → F) : Matrix (M × T) (A × L) F :=
  Matrix.of fun mt al => Z (al.1, al.2, mt.1, mt.2)

/-- Vertical transmission: bottom row to top row. -/
@[expose] public def vcut (Z : A × L × M × T → F) : Matrix (L × M) (A × T) F :=
  Matrix.of fun lm at' => Z (at'.1, lm.1, lm.2, at'.2)

end

open OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open Real (exp)

variable {I D b V A C F : Type} [Field F] {n : ℕ}

variable (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    [Fintype I] [Fintype D] [Fintype b] [Fintype V]

/-- Horizontal rank bound from the common-kernel splitting.
To use the stack rank lemma we re-attach each transport-axis pair to its packet data:
now we have local matrices of input width Db, and the difference of these local
matrices is exactly the discrepancy of the transport data. -/
public theorem rank_hcut_tail {lam κ B r : ℝ}
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B)))
    (hsplit : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (card (D × b) : ℝ) ^ n)
      (hcut (tailTensor β m l R f g)) := by
  let P (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * f (m x) v a
  let Q (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * g i j (l y) v a
  have hpq (i : I) (j : Fin n) :
      Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j := by
    ext
    exact mul_sub ..
  simp only [hpq] at hsplit
  have stack := hsplit.rank_stack_tail P Q hd hd' hr hcost
  have eqn : hcut (tailTensor β m l R f g) =
      (vcat (fun i => tail β (P i) (Q i))).submatrix
        (fun ((i, y), v) => (i, fun j => (y j, v j)))
        (fun (a, x) j => (x j, a j)) := by
    ext ⟨⟨i, y⟩, v⟩ ⟨a, x⟩
    simp only [hcut, tailTensor, Matrix.of_apply, Matrix.submatrix_apply, vcat, tail,
      Matrix.sum_apply, Finset.mul_sum, piKronecker_apply, ← Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl (fun J _ => Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ J <;> simp [hj, P, Q, mul_sub]
  rw [eqn]
  exact stack.submatrix _ _

private theorem rank_of_rows {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    {Z : Matrix S T F} (r : S → F) (s : S → U) (Y : Matrix U T F)
    (h : ∀ x y, Z x y = r x * Y (s x) y) : LowRank (card U) Z := by
  classical
  have : Z = Matrix.diagonal r * Y.submatrix s id := by
    ext x y
    simpa using h x y
  rw [this]
  exact ((LowRank.height Y).submatrix s id).mul_left _

/-- Vertical rank bounded independently of D and V. -/
public theorem rank_vcut_tail [Fintype A] [Fintype C] :
    LowRank (card (I × (Fin n → A) × (Fin n → C)))
      (vcut (tailTensor β m l R f g)) :=
  rank_of_rows
    (fun (x, i, y) => ∏ j, R i j (y j) (x j))
    (fun (x, i, y) => (i, m ∘ x, l ∘ y))
    (.of fun (i, α, δ) (a, v) => tail β (f ∘ α) (fun j => g i j (δ j)) v a)
    (fun _ _ => rfl)

end OAI.NumberTheory.ABC.Cost
end

end

/-!
# Rectangle estimate from two ranks

`UpperPrice.cheap_rectangle` is the variant of the rectangle estimate
of Section 10 needed in Section 12.1.

We place packet legs at the bottom corners of the unit-width rectangle
and transport legs at the top corners. This placement is the midpoint of
a horizontal two-point placement and a vertical two-point placement.
Thus we can pay with a combination of two flattening ranks, with only
a constant overhead from the upper price midpoint rule.

We also incorporate the cost to move the packet legs out to A and T
(left and right, respectively).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)

variable {A L M T F : Type}

private abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))

private theorem map_quad {S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t : Layout S (A × L × M × T)).map f =
      quad (f a) (f l) (f m) (f t) := by
  simp only [quad, Layout.map_prod, Layout.map_atom]

variable [Field F] [Fintype A] [Fintype L] [Fintype M] [Fintype T]
variable (R : UpperPrice F)

include R

/-- Horizontal collapse has price bounded by the hcut rank. -/
private theorem cheap_horizontal (x y : Plane) {Z : A × L × M × T → F} {h : ℝ}
    (hh : (hcut Z).rank ≤ exp h) :
    R.Cheap (quad x x y y) Z (dist y x * h) := by
  refine (R.matrix_of_rank_le y x hh).of_pull
    (fun (a, l, m, t) => ((m, t), (a, l))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.2.1 e) (r.2.2.2 e), fun e => Prod.ext (r.1 e) (r.2.1 e)⟩

/-- Vertical collapse has price bounded by the vcut rank. -/
private theorem cheap_vertical (x y : Plane) {Z : A × L × M × T → F} {v : ℝ}
    (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad x y y x) Z (dist y x * v) := by
  refine (R.matrix_of_rank_le y x hv).of_pull
    (fun (a, l, m, t) => ((l, m), (a, t))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.1 e) (r.2.2.1 e), fun e => Prod.ext (r.1 e) (r.2.2.2 e)⟩

/-- Midpoint step on the rectangle itself. We take nonnegative height here. -/
private theorem cheap_mid (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad s.L0 s.L s.M s.M0) Z (h + s.t * v + log 2) := by
  let layout : Layout (ℝ × ℝ) (A × L × M × T) :=
    quad (0, 0) (0, s.t) (1, s.t) (1, 0)
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2 * z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt 0 (2 * z.2)
  have dx : dist (pt 2 0) (pt 0 0) = 2 := by
    rw [dist_comm, Scene.dist_pt]
    simp
  have dy : dist (pt 0 (2 * s.t)) (pt 0 0) = 2 * s.t := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by positivity : 0 ≤ 2 * s.t)
  have horiz_layout : layout.map horizontal =
      quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0) := by
    simp only [layout, map_quad, horizontal, mul_zero, mul_one]
  have horiz : R.Cheap (layout.map horizontal) Z (2 * h) := by
    simpa only [horiz_layout, dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2 * s.t * v) := by
    simpa only [layout, map_quad, vertical, mul_zero, dy] using
      cheap_vertical R (pt 0 0) (pt 0 (2 * s.t)) hv
  let sites : Finset Plane := {pt 2 0, pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites : Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2 := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2 : ℝ)⁻¹ • vertical + (2 : ℝ)⁻¹ • horizontal) (x, y) = pt x y := by
    ext i
    fin_cases i <;> simp [horizontal, vertical, Scene.pt]
  rw [width] at middle
  simp only [layout, map_quad, point] at middle
  exact middle.mono (by linarith only)

private theorem move {a l m t : Plane} (a' t' : Plane) {Z : A × L × M × T → F} {b : ℝ}
    (hc : R.Cheap (quad a l m t) Z b) :
    R.Cheap (quad a' l m t') Z
      (b + (dist a a' * log (Nat.card A) + dist t t' * log (Nat.card T))) := by
  -- Tensor with wires a-a' and t-t'; sum the shared packet indices at
  -- their old positions, exposing them at the outer ends of the wires.
  refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
    ((Layout.atom a A).prod (.atom t T))
    (fun ((i', x, y, j'), (i, j)) => ((i, x, y, j), (i, i'), (j, j'))) (fun _ => 1)
    ?_ (Layout.pure_const ..) ?_
  · intro _ _ _ h
    exact ⟨⟨h.2.1, h.1.2.1, h.1.2.2.1, h.2.2⟩, ⟨h.2.1, h.1.1⟩, h.2.2, h.1.2.2.2⟩
  · rintro ⟨i, x, y, j⟩
    classical
    simp [Fintype.sum_prod_type, OAI.NumberTheory.Transcendence.Tensor.wire]

/-- Rectangle inequality including outward motions along the bottom row. -/
public theorem cheap_rectangle (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap
      ((Layout.atom s.A A).prod
        ((Layout.atom s.L L).prod ((Layout.atom s.M M).prod (.atom s.T T))))
      Z (h + s.t * v + log 2 + (log (Fintype.card A) + s.g * log (Fintype.card T))) := by
  have hc := cheap_mid R s ht mid hw hn hh hv
  simpa only [dist_comm s.L0 s.A, s.dist_AL0, s.dist_M0T, one_mul,
    Nat.card_eq_fintype_card] using move R s.A s.T hc

end OAI.NumberTheory.ABC.Cost.UpperPrice
