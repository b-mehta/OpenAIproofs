module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import Mathlib.Algebra.MvPolynomial.Equiv
public import OAI.NumberTheory.Transcendence.MatrixApprox.Route
public import Mathlib.LinearAlgebra.Matrix.Vec
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular

section
-- merged from OAI.NumberTheory.Transcendence.Exponential.Lift.Completion

/-!
# The completed polynomial register

We implement the completion in P4 § “An equivariant lift of the probes”.
On variables `y,z` (“lower”, “central”), use a high degree cutoff
and box individual degrees in `z`. Complete with an inert, low
relative dimension summand, so basis vectors have product layout:
an arbitrary y monomial (degree up to the cutoff) paired with
an arbitrary z monomial in the box.

`Book.act` is the representation of triangular affines
`(y,z) ↦ (Ay+u, ℓy + t z + v)` on this register (dual to pullback,
plus the identity on the completion). The basic operations
are linear transport `H`, shears `X`, translations `Y,Z` and
central grading operator `scale`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift

open PolyAction MvPolynomial Matrix

structure Book where
  σ : Type
  τ : Type
  [finY : Fintype σ]
  [finZ : Fintype τ]
  [decY : DecidableEq σ]
  [decZ : DecidableEq τ]
  d : ℕ
  m : ℕ
  [pos : NeZero m]

namespace Book

attribute [instance] finY finZ decY decZ pos

variable (b : Book)

abbrev Lower := Mon b.σ b.d
abbrev Pages := b.τ → Fin b.m
abbrev Leaf := b.Lower × b.Pages

def powers (p : b.Leaf) : b.σ ⊕ b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim p.1.val fun i => (p.2 i).val)

def wt (z : b.Pages) := ∑ i, (z i).val

@[simp] lemma powers_inl (p : b.Leaf) (i) : b.powers p (.inl i) = p.1.val i := rfl
@[simp] lemma powers_inr (p : b.Leaf) (i) : b.powers p (.inr i) = (p.2 i).val := rfl

lemma powers_injective : Function.Injective b.powers := by
  intro p q h
  refine Prod.ext (Mon.ext (Finsupp.ext fun i => ?_)) (funext fun i => Fin.ext ?_)
  · rw [← powers_inl, ← powers_inl, h]
  · rw [← powers_inr, ← powers_inr, h]

lemma degree_powers (p : b.Leaf) :
    (b.powers p).degree = p.1.val.degree + b.wt p.2 := by
  simp [Finsupp.degree_eq_sum, wt, Fintype.sum_sum_type]

lemma powers_surj (a : b.σ ⊕ b.τ →₀ ℕ) (ha : a.degree ≤ b.d)
    (hm : ∀ i, a (.inr i) < b.m) : a ∈ Set.range b.powers := by
  let a' : b.σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a (.inl i)
  have hae : a'.degree ≤ b.d := by
    rw [Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type] at ha
    exact le_trans (Nat.le_add_right ..) ha
  exact ⟨(⟨a', hae⟩, fun i => ⟨_, hm i⟩), Finsupp.ext fun i => by cases i <;> rfl⟩

abbrev Good (p : b.Leaf) := (b.powers p).degree ≤ b.d

/-- Weight including zero on the completion. -/
def weight (p : b.Leaf) := if b.Good p then b.wt p.2 else 0

section Operations

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (A : Matrix b.σ b.σ R) (ℓ : Matrix b.τ b.σ R)
  (t : R) (u : b.σ → R) (v : b.τ → R)

def lin : Matrix (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) R :=
  fromBlocks A 0 ℓ (t • 1)

def raw : Matrix b.Leaf b.Leaf R :=
  subMat b.powers b.powers (affine (b.lin A ℓ t) (Sum.elim u v))

def act : Matrix b.Leaf b.Leaf R :=
  .of fun p q => if b.Good p then b.raw A ℓ t u v p q else (1 : Matrix _ _ R) p q

lemma support {p : b.Leaf} (hp : b.Good p) :
    ∀ n ∈ (monoEval (b.powers p) (affine (b.lin A ℓ t) (Sum.elim u v))).support,
      n.degree ≤ b.d ∧ n ∈ Set.range b.powers := by
  intro n hn
  let r (a c : b.σ ⊕ b.τ →₀ ℕ) :=
    c.degree ≤ a.degree ∧ ∀ i, c (.inr i) ≤ a (.inr i)
  have h : r (b.powers p) n := by
    refine mem_support_monoEval_affine_rel r (by simp [r]) ?_ ?_ (by simp [r]) hn
    · rintro a a' c c' ⟨ha, hc⟩ ⟨ha', hc'⟩
      exact ⟨by simpa using add_le_add ha ha', fun i => add_le_add (hc i) (hc' i)⟩
    · refine fun i j hij => ⟨by simp, ?_⟩
      cases j with
      | inl => simp [Finsupp.single_apply]
      | inr j =>
        have : i = Sum.inr j := by
          cases i <;> contrapose! hij <;> simp_all [lin, Matrix.one_apply]
        simp [this]
  have hd := h.1.trans hp
  exact ⟨hd, b.powers_surj _ hd fun i =>
    (h.2 i).trans_lt (by rw [powers_inr]; exact (p.2 i).isLt)⟩

lemma act_good {p : b.Leaf} (hp : b.Good p) (q) :
    b.act A ℓ t u v p q = b.raw A ℓ t u v p q := ite_eq_left hp

lemma act_bad {p : b.Leaf} (hp : ¬ b.Good p) (q) :
    b.act A ℓ t u v p q = (1 : Matrix _ _ R) p q := ite_eq_right hp

section Comp

variable (A' : Matrix b.σ b.σ R) (ℓ' : Matrix b.τ b.σ R)
  (t' : R) (u' : b.σ → R) (v' : b.τ → R)

lemma lin_mul :
    b.lin A ℓ t * b.lin A' ℓ' t' =
    b.lin (A * A') (ℓ * A' + t • ℓ') (t * t') := by
  simp [lin, fromBlocks_multiply, smul_smul]
  rw [mul_comm t]

lemma lin_comp :
    b.lin A ℓ t *ᵥ Sum.elim u' v' + Sum.elim u v =
    Sum.elim (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  funext i
  cases i <;> simp [lin, fromBlocks_mulVec, Function.comp_def, smul_mulVec]

lemma raw_mul {p : b.Leaf} (hp : b.Good p) (q) :
    (b.raw A ℓ t u v * b.raw A' ℓ' t' u' v') p q =
    b.raw (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) p q := by
  unfold raw
  rw [subMat_mul_apply_of_support b.powers_injective
    (fun n hn => (b.support _ _ _ _ _ hp n hn).2)]
  simp_rw [bind₁_affine_affine, lin_mul, lin_comp]

lemma act_mul :
    b.act A ℓ t u v * b.act A' ℓ' t' u' v' =
    b.act (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  ext p q
  by_cases hp : b.Good p
  · rw [act_good _ _ _ _ _ _ hp, ← raw_mul _ _ _ _ _ _ _ _ _ _ _ hp, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_good _ _ _ _ _ _ hp]
    by_cases hk : b.raw A ℓ t u v p k = 0
    · simp [hk]
    rw [act_good _ _ _ _ _ _ (show b.Good k from
      (b.support A ℓ t u v hp _ (mem_support_iff.mpr hk)).1)]
  · rw [Matrix.mul_apply]
    simp [b.act_bad _ _ _ _ _ hp, Matrix.one_apply]

end Comp

lemma lin_one : b.lin (1 : Matrix _ _ R) 0 1 = 1 := by
  simp [lin]

lemma act_one : b.act (1 : Matrix _ _ R) 0 1 0 0 = 1 := by
  have he : Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 := funext fun i => by cases i <;> rfl
  ext p q
  simp [act, raw, he, lin_one, subMat_X _ b.powers_injective]

lemma map_lin (φ : R →+* S) :
    (b.lin A ℓ t).map φ = b.lin (A.map φ) (ℓ.map φ) (φ t) := by
  ext i j
  cases i <;> cases j <;> simp [lin, Matrix.one_apply]
  split_ifs <;> simp

lemma map_raw (φ : R →+* S) :
    (b.raw A ℓ t u v).map φ =
    b.raw (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  have he : φ ∘ Sum.elim u v = Sum.elim (φ ∘ u) (φ ∘ v) :=
    funext fun i => by cases i <;> rfl
  simp_rw [raw, map_subMat, map_affine, map_lin, he]

lemma map_act (φ : R →+* S) :
    (b.act A ℓ t u v).map φ =
    b.act (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  ext p q
  simp only [act, Matrix.map_apply, of_apply]
  split_ifs
  · exact congrFun (congrFun (b.map_raw A ℓ t u v φ) p) q
  · simp [Matrix.one_apply]

def H := b.act A 0 1 0 0
def X := b.act 1 ℓ 1 0 0
def Y := b.act 1 0 1 u 0
def Z := b.act 1 0 1 0 v
def scale := b.act 1 0 t 0 0

@[simp] lemma H_one : b.H (1 : Matrix b.σ b.σ R) = 1 :=
  b.act_one

lemma H_mul (A' : Matrix b.σ b.σ R) :
    b.H A * b.H A' = b.H (A * A') := by
  simp [H, act_mul]

lemma map_H (φ : R →+* S) :
    (b.H A).map φ = b.H (A.map φ) := by
  simp [H, map_act, Function.comp_def]
  rfl

@[simp] lemma X_zero : b.X (0 : Matrix b.τ b.σ R) = 1 :=
  b.act_one

lemma X_mul (ℓ' : Matrix b.τ b.σ R) :
    b.X ℓ * b.X ℓ' = b.X (ℓ + ℓ') := by
  simp [X, act_mul]

lemma map_X (φ : R →+* S) :
    (b.X ℓ).map φ = b.X (ℓ.map φ) := by
  simp [X, map_act, Function.comp_def]
  rfl

@[simp] lemma Y_zero : b.Y (0 : b.σ → R) = 1 :=
  b.act_one

lemma Y_mul (u' : b.σ → R) :
    b.Y u * b.Y u' = b.Y (u + u') := by
  simp [Y, act_mul, add_comm]

lemma map_Y (φ : R →+* S) :
    (b.Y u).map φ = b.Y (φ ∘ u) := by
  simp [Y, map_act, Function.comp_def]
  rfl

lemma X_H : b.X ℓ * b.H A = b.H A * b.X (ℓ * A) := by
  simp [X, H, act_mul]

lemma H_Y : b.H A * b.Y u = b.Y (A *ᵥ u) * b.H A := by
  simp [Y, H, act_mul]

lemma X_Y :
    b.X ℓ * b.Y u = b.Y u * b.X ℓ * b.Z (ℓ *ᵥ u) := by
  simp [X, Y, Z, act_mul]

lemma Z_X : b.Z v * b.X ℓ = b.X ℓ * b.Z v := by
  simp [Z, X, act_mul]

lemma scale_X : b.scale t * b.X ℓ = b.X (t • ℓ) * b.scale t := by
  simp [scale, X, act_mul]

lemma scale_Y : b.scale t * b.Y u = b.Y u * b.scale t := by
  simp [scale, Y, act_mul]

lemma scale_H : b.scale t * b.H A = b.H A * b.scale t := by
  simp [scale, H, act_mul]

lemma scale_eq : b.scale t = diagonal fun p => t ^ b.weight p := by
  ext p q
  rw [scale, diagonal_apply]
  by_cases hp : b.Good p
  · have hl : b.lin 1 0 t = diagonal (Sum.elim (fun _ => 1) fun _ => t) := by
      ext i j
      cases i <;> cases j <;> simp [lin, diagonal_apply, Matrix.one_apply]
    rw [b.act_good _ _ _ _ _ hp, raw, subMat_apply, hl,
        show Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 by ext i; cases i <;> rfl,
        monoEval_affine_diagonal, coeff_monomial_apply, weight, ite_eq_left hp]
    simp [b.powers_injective.eq_iff, monoEval_prod, Fintype.prod_sum_type,
      Finset.prod_pow_eq_pow_sum, wt]
  · rw [b.act_bad _ _ _ _ _ hp, weight, ite_eq_right hp, pow_zero, Matrix.one_apply]

/-- On rows not belonging to the completion, a z translation factors
across central cells. -/
lemma Z_good {p : b.Leaf} (hp : b.Good p) (q : b.Leaf) :
    b.Z v p q = (1 : Matrix _ _ R) p.1 q.1 *
      ∏ i, (((p.2 i).val.choose (q.2 i).val : R) *
        v i ^ ((p.2 i).val - (q.2 i).val)) := by
  have h :=
    coeff_monoEval_affine_shift_prod (0 : b.σ → R) p.1.val q.1.val
  change affMat b.d 1 0 p.1 q.1 = _ at h
  rw [affMat_one] at h
  rw [Z, b.act_good _ _ _ _ _ hp, raw, subMat_apply, lin_one,
    coeff_monoEval_affine_shift_prod, Fintype.prod_sum_type, h]
  rfl

end Operations

section Complexity

lemma totalDegree_H_le {R I : Type*} [CommSemiring R] {r : ℕ}
    {A : Matrix b.σ b.σ (MvPolynomial I R)} (hA : ∀ i j, (A i j).totalDegree ≤ r) (p q) :
    (b.H A p q).totalDegree ≤ b.d * r := by
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (totalDegree_subMat_le _ _ (d := r) (fun i => ?_) _ _).trans
      (Nat.mul_le_mul_right _ hp)
    refine coeff_affine_prop (fun p => totalDegree p ≤ r) (by simp) (fun j => ?_)
      (by cases i <;> simp)
    cases i <;> cases j <;> simp [lin, hA, Matrix.one_apply]
    split_ifs <;> simp
  · rw [b.act_bad _ _ _ _ _ hp, Matrix.one_apply]
    split_ifs <;> simp

lemma norm_H_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {r : ℝ} (hr : 1 ≤ r)
    {A : Matrix b.σ b.σ R} (hA : ∀ i j, ‖A i j‖ ≤ r) (p q) :
    ‖b.H A p q‖ ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) ^ b.d := by
  have hr0 := zero_le_one.trans hr
  have hbase : 1 ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hr
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (norm_subMat_le (zero_le_one.trans hbase)
      (norm_affine_le (fun i j => ?_) (fun i => by cases i <;> simp [hr0])) _ _ _ _).trans
      (pow_le_pow_right₀ hbase hp)
    cases i <;> cases j <;> simp [lin, Matrix.one_apply, hA, hr0]
    split_ifs <;> simp [hr, hr0]
  · refine le_trans ?_ (one_le_pow₀ hbase)
    rw [b.act_bad _ _ _ _ _ hp, Matrix.one_apply]
    split_ifs <;> simp

end Complexity

section Waste

open Fintype

lemma wt_le (z : b.Pages) : b.wt z ≤ card b.τ * b.m :=
  (Finset.sum_le_sum (fun i _ => (z i).isLt.le)).trans (by simp)

private lemma shell (d k z : ℕ) (hz : z ≤ d) :
    ((d+k).choose k - (d-z+k).choose k) * d ≤
      z * k * (d+k).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (d+k.succ).choose k.succ ≤
        (d-z+k.succ).choose k.succ + z * (d+k).choose k := by
      induction z with
      | zero => simp
      | succ z ih =>
        specialize ih (by omega)
        apply ih.trans
        rw [show d-z+k.succ = (d-z.succ+k.succ).succ by omega,
          Nat.choose_succ_succ, Nat.succ_mul]
        have := Nat.choose_le_choose k (show d-z.succ+k.succ ≤ d+k by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
    calc
      _ ≤ (z * (d+k).choose k) * (d+k).succ :=
        Nat.mul_le_mul (Nat.sub_le_iff_le_add'.mpr h) (by omega)
      _ = z * ((d+k).succ * (d+k).choose k) := by ac_rfl
      _ = _ := by
        rw [Nat.succ_eq_add_one, Nat.add_one_mul_choose_eq]
        rw [add_assoc]
        ac_rfl

private lemma lower_count (z : ℕ) (hz : z ≤ b.d) :
    (card b.Lower - card (Mon b.σ (b.d-z))) * b.d ≤
      z * card b.σ * card b.Lower := by
  unfold Lower
  rw [Mon.card, Mon.card]
  exact shell _ _ z hz

lemma bad_count (hz : card b.τ * b.m ≤ b.d) :
    card {p // ¬ b.Good p} * b.d ≤
      (card b.τ * b.m * card b.σ) * card b.Leaf := by
  let z := card b.τ * b.m
  let g (m : Mon b.σ (b.d-z)) : b.Lower := ⟨m.val, m.le.trans (Nat.sub_le ..)⟩
  let f (p : Mon b.σ (b.d-z) × b.Pages) : {p // b.Good p} := ⟨(g p.1, p.2), by
    rw [Good, degree_powers]
    exact (Nat.add_le_add p.1.le (b.wt_le p.2)).trans (Nat.sub_add_cancel hz).le⟩
  have hg : Function.Injective g := fun _ _ e => Mon.ext (congrArg (@Mon.val b.σ b.d) e)
  have hf : Function.Injective f := fun _ _ e =>
    Prod.ext (hg (congrArg (·.val.1) e)) (congrArg (·.val.2) e)
  have h := card_le_of_injective f hf
  rw [card_subtype_compl, card_prod]
  rw [card_prod] at h
  apply (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h (card b.Lower * card b.Pages))).trans
  rw [← Nat.sub_mul, mul_right_comm, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (b.lower_count z hz)

/-- Relative dimension of the trivial completion. -/
def waste : ℝ := card {p // ¬ b.Good p} / (card b.Leaf : ℝ)

lemma waste_nonneg : 0 ≤ b.waste := by unfold waste; positivity

lemma waste_le (hd : 0 < b.d) (hz : card b.τ * b.m ≤ b.d) :
    b.waste ≤ (card b.τ * b.m * card b.σ : ℝ) / b.d := by
  unfold waste
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr card_pos) (by positivity)]
  exact_mod_cast b.bad_count hz

end Waste

end Book
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

end

/-!
# A common Heisenberg register

For papers 3 and 4. This file: register design, raw instructions and
the Weyl laws (within a block, then globally).

We keep the workspace representative `y` (one column of coordinates
per column label) and `x` (a matrix of linear forms packed across all
row labels). Their commutator pairing is just matrix product, giving
one vector per cell.

Two parallel realizations are used:
* finite semantics modulo n. The central coordinates act by a
  representation on one pad per cell (e.g. translations, or phases).
* polynomial register. Each cell sees the central shift as a scalar.

`Layout` arranges the coordinates. Our matrices and formulas don't
need any group presentation: just the indicated pairings and
operations. Products of commands act with the **rightmost** first.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox
open scoped Kronecker

-- Instance terms for the finite state layout, with multiple matrices,
-- function spaces and products, can legitimately be large.
set_option synthInstance.maxSize 1024

/-- `V` indexes carrier coordinates, `T` the coordinates of a central
vector. Other parameters are level n, degree d, scalar shift register
size m, row/column labels, and the tag type `Pad` at each cell. -/
structure Layout where
  n : ℕ
  [pos : NeZero n]
  V : Type
  T : Type
  Row : Type
  Col : Type
  Pad : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finT : Fintype T]
  [decT : DecidableEq T]
  [finRow : Fintype Row]
  [decRow : DecidableEq Row]
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  [finPad : Fintype Pad]
  [decPad : DecidableEq Pad]
  [nePad : Nonempty Pad]
  d : ℕ
  m : ℕ
  [mpos : NeZero m]

namespace Layout
attribute [instance] pos finV decV finT decT finRow decRow finCol decCol finPad decPad nePad mpos

variable (L : Layout)

abbrev Cell := L.Col × L.Row
abbrev Axis := L.Col × L.V
abbrev Lens := L.Row × L.T
abbrev Zn := ZMod L.n

abbrev XDir (R : Type*) := Matrix L.Lens L.V R
abbrev YDir (R : Type*) := Matrix L.V L.Col R
abbrev ZDir (R : Type*) := Matrix L.Lens L.Col R
abbrev Shear (R : Type*) := Matrix L.Row L.V R

abbrev XY := L.XDir L.Zn × L.YDir L.Zn

abbrev book : Book := { σ := L.Axis, τ := L.Cell, d := L.d, m := L.m }

abbrev Leaf := L.book.Leaf
abbrev PadAll := L.Cell → L.Pad
abbrev Reg := L.Leaf × L.PadAll
abbrev Shell (H : Type) := L.XY × H
abbrev State (H : Type) := L.Reg × L.Shell H

abbrev PadRule (R : Type*) := (L.T → L.Zn) → Matrix L.Pad L.Pad R

variable {H : Type} {R S : Type*}

def cell (z : L.ZDir R) (c : L.Cell) : L.T → R :=
  fun i => z (c.2, i) c.1

def padAll [CommMonoid R] (p : L.PadRule R) (z : L.ZDir L.Zn) :
    Matrix L.PadAll L.PadAll R :=
  piKronecker fun c => p (L.cell z c)

structure PadRep [Semiring R] (p : L.PadRule R) : Prop where
  zero : p 0 = 1
  add (x y) : p (x + y) = p x * p y

section Blocks
variable [CommSemiring R] [CommSemiring S]

def hBlock (a : Matrix L.V L.V R) : Matrix L.Reg L.Reg R :=
  L.book.H (1 ⊗ₖ a) ⊗ₖ 1

def xBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (r : L.Shear R) :
    Matrix L.Reg L.Reg R :=
  L.book.X (1 ⊗ₖ r) ⊗ₖ L.padAll p z

def yBlock (v : L.YDir R) : Matrix L.Reg L.Reg R :=
  L.book.Y v.vec ⊗ₖ 1

def zBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (w : Matrix L.Row L.Col R) :
    Matrix L.Reg L.Reg R :=
  L.book.Z w.vec ⊗ₖ L.padAll p z

lemma padAll_zero {p : L.PadRule R} (hp : L.PadRep p) :
    L.padAll p 0 = 1 := by
  change piKronecker (fun _ : L.Cell => p 0) = _
  rw [hp.zero, piKronecker_one]

lemma padAll_add {p : L.PadRule R} (hp : L.PadRep p) (z z' : L.ZDir L.Zn) :
    L.padAll p (z + z') = L.padAll p z * L.padAll p z' := by
  change piKronecker (fun i => p (L.cell z i + L.cell z' i)) = _
  simp_rw [hp.add]
  rw [piKronecker_mul]
  rfl

lemma map_padAll (p : L.PadRule R) (z) (φ : R →+* S) :
    (L.padAll p z).map φ = L.padAll (fun a => (p a).map φ) z :=
  (piKronecker_map _ φ).symm

variable (a a' : Matrix L.V L.V R) (v v' : L.YDir R)
variable (p : L.PadRule R) (z z' : L.ZDir L.Zn)
variable (r r' : L.Shear R) (w w' : Matrix L.Row L.Col R)

lemma map_xBlock (φ : R →+* S) :
    (L.xBlock p z r).map φ = L.xBlock (fun a => (p a).map φ) z (r.map φ) := by
  simp [xBlock, map_kronecker, Book.map_X, map_padAll]

lemma map_yBlock (φ : R →+* S) :
    (L.yBlock v).map φ = L.yBlock (v.map φ) := by
  simp [yBlock, map_kronecker, Book.map_Y, vec_map]

@[simp] lemma hBlock_one :
    L.hBlock (1 : Matrix _ _ R) = 1 := by simp [hBlock]

lemma hBlock_mul :
    L.hBlock a * L.hBlock a' = L.hBlock (a * a') := by
  simp [hBlock, ← mul_kronecker_mul, Book.H_mul]

@[simp] lemma yBlock_zero :
    L.yBlock (0 : L.YDir R) = 1 := by simp [yBlock]

lemma yBlock_mul :
    L.yBlock v * L.yBlock v' = L.yBlock (v + v') := by
  simp [yBlock, ← mul_kronecker_mul, Book.Y_mul]

lemma xBlock_hBlock :
    L.xBlock p z r * L.hBlock a = L.hBlock a * L.xBlock p z (r * a) := by
  simp [xBlock, hBlock, ← mul_kronecker_mul, Book.X_H]

lemma hBlock_yBlock :
    L.hBlock a * L.yBlock v = L.yBlock (a * v) * L.hBlock a := by
  simp [hBlock, yBlock, ← mul_kronecker_mul, Book.H_Y, ← vec_mul_eq_mulVec]

variable {p} (hp : L.PadRep p)
include hp

lemma xBlock_zero : L.xBlock p 0 0 = 1 := by
  simp [xBlock, L.padAll_zero hp]

lemma xBlock_mul :
    L.xBlock p z r * L.xBlock p z' r' = L.xBlock p (z + z') (r + r') := by
  simp [xBlock, ← mul_kronecker_mul, Book.X_mul, L.padAll_add hp, kronecker_add]

lemma xBlock_yBlock :
    L.xBlock p (z + z') r * L.yBlock v =
      L.yBlock v * L.xBlock p z r * L.zBlock p z' (r * v) := by
  simp [xBlock, yBlock, zBlock, ← mul_kronecker_mul, Book.X_Y, L.padAll_add hp,
    ← vec_mul_eq_mulVec]

lemma zBlock_xBlock :
    L.zBlock p z w * L.xBlock p z' r = L.xBlock p z' r * L.zBlock p z w := by
  simp [zBlock, xBlock, ← mul_kronecker_mul, Book.Z_X, ← L.padAll_add hp, add_comm]

end Blocks

/-! ## Instructions

Raw X and Y have a finite increment depending on the spine,
and a polynomial shear or translation. X also acts on pads via
the product of its finite increment with current finite Y-state.
-/

def advX (dx : H → L.XDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1 + dx s.2, s.1.2), s.2)
  invFun s := ((s.1.1 - dx s.2, s.1.2), s.2)
  left_inv s := by simp
  right_inv s := by simp

def advY (dy : H → L.YDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1, s.1.2 + dy s.2), s.2)
  invFun s := ((s.1.1, s.1.2 - dy s.2), s.2)
  left_inv s := by simp
  right_inv s := by simp

def advH (σ : Equiv.Perm H) : Equiv.Perm (L.Shell H) :=
  Equiv.prodCongr (.refl L.XY) σ

@[simp] lemma advX_apply (dx : H → L.XDir L.Zn) (s) :
    L.advX dx s = ((s.1.1 + dx s.2, s.1.2), s.2) := rfl

@[simp] lemma advY_apply (dy : H → L.YDir L.Zn) (s) :
    L.advY dy s = ((s.1.1, s.1.2 + dy s.2), s.2) := rfl

@[simp] lemma advH_apply (σ : Equiv.Perm H) (s) :
    L.advH σ s = (s.1, σ s.2) := rfl

section
variable [DecidableEq H] [CommSemiring R] [CommSemiring S]
variable (p : L.PadRule R) (dx : H → L.XDir L.Zn) (dy : H → L.YDir L.Zn)
  (r : L.Shear R) (v : L.YDir R)

/-- X instruction (including pad action). -/
def rawX : Matrix (L.State H) (L.State H) R :=
  route (L.advX dx) fun s => L.xBlock p (dx s.2 * s.1.2) r

/-- Y instruction. -/
def rawY : Matrix (L.State H) (L.State H) R :=
  route (L.advY dy) fun _ => L.yBlock v

lemma map_rawX (φ : R →+* S) :
    (L.rawX p dx r).map φ = L.rawX (fun a => (p a).map φ) dx (r.map φ) := by
  simp [rawX, map_route, map_xBlock]

lemma map_rawY (φ : R →+* S) :
    (L.rawY dy v).map φ = L.rawY dy (v.map φ) := by
  simp [rawY, map_route, map_yBlock]

end

section Inflate

def inflateEquiv (H : Type) : ((H × L.Leaf) × (L.XY × L.PadAll)) ≃ L.State H where
  toFun := fun ((h, k), (xy, j)) => ((k, j), (xy, h))
  invFun := fun ((k, j), (xy, h)) => ((h, k), (xy, j))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lift a drive command to the layout register by replication. -/
def inflate [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R) :
    Matrix (L.State H) (L.State H) R :=
  reindex (L.inflateEquiv H) (L.inflateEquiv H) (a ⊗ₖ 1)

variable [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R)

lemma inflate_apply (t s : L.State H) :
    L.inflate a t s =
      if t.2.1 = s.2.1 ∧ t.1.2 = s.1.2 then
        a (t.2.2, t.1.1) (s.2.2, s.1.1) else 0 := by
  change a (t.2.2,t.1.1) (s.2.2,s.1.1) * (1 : Matrix _ _ R) (t.2.1, t.1.2) (s.2.1, s.1.2) = _
  simp [Matrix.one_apply]

lemma map_inflate [Semiring S] (φ : R →+* S) :
    (L.inflate a).map φ = L.inflate (a.map φ) := by
  rw [inflate, map_reindex, map_kronecker]
  simp [inflate]

end Inflate

open Fintype in
lemma near_inflate [NormedField R] [Fintype H]
    {a b : Matrix (H × L.Leaf) (H × L.Leaf) R} {r e : ℝ}
    (h : Near (r * card (H × L.Leaf)) e a b) :
    Near (r * card (L.State H)) e (L.inflate a) (L.inflate b) := by
  rw [inflate, inflate, ← card_congr (L.inflateEquiv H), card_prod, Nat.cast_mul, ← mul_assoc]
  rw [← add_zero e]
  exact (h.kronecker_right MatSmall.one).reindex _ _

lemma small_inflate [NormedField R]
    {a : Matrix (H × L.Leaf) (H × L.Leaf) R} {u : ℝ}
    (h : MatSmall u a) :
    MatSmall u (L.inflate a) := by
  rw [inflate, ← add_zero u]
  exact (h.kronecker MatSmall.one).reindex _ _

/-! ## The exact system

At a reference or saving place we arrange for the finite and
polynomial actions to have the required interaction. Finite
increments are expressed using a moving frame; we can twist to
keep the raw finite formulas the same even across two frame systems.
At a place of interest, use current Betti coordinates unless specified.
-/

section Sense
variable {α : Type}

def sense [Zero R] (ℓ : L.T → R) : Matrix L.Row L.Lens R :=
  .of fun i j => if i = j.1 then ℓ j.2 else 0

lemma sense_mul [Semiring R] (ℓ : L.T → R) (a : Matrix L.Lens α R) (i j) :
    (L.sense ℓ * a) i j = ℓ ⬝ᵥ fun t => a (i,t) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [sense, dotProduct]

def repeatRows [CommSemiring R] (r : GL L.T R) : GL L.Lens R where
  val := 1 ⊗ₖ r.val
  inv := 1 ⊗ₖ r⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]

lemma cell_repeatRows [CommSemiring R] (r : GL L.T R) (z : L.ZDir R) (c : L.Cell) :
    L.cell ((L.repeatRows r).val * z) c = r.val *ᵥ L.cell z c := by
  ext i
  change ((((1 : Matrix L.Row L.Row R) ⊗ₖ r.val) * z) (c.2,i) c.1) = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mulVec, dotProduct, cell]

end Sense

/-- The comparison and pad of a complex realization, independent of spine. -/
structure System where
  C : GL L.V ℂ
  ℓ : L.T → ℂ
  /-- Sends current central coordinates to pad's coordinates. -/
  twist : GL L.T L.Zn
  p : L.PadRule ℂ
  padRep : L.PadRep p

scoped notation:max "castZ[" R "] " x:max => Matrix.map x (Int.castRingHom R)

namespace System
variable {L} (S : System L)

/-- Sends current X (or Z) coordinates to raw. -/
def turn := L.repeatRows S.twist

variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)

/-- dR action on V of a current Betti transformation. -/
def lin : Matrix L.V L.V ℂ := S.C.val * castZ[ℂ] a.val * S.C⁻¹.val

def shear : L.Shear ℂ := L.sense S.ℓ * castZ[ℂ] x * S.C⁻¹.val

def liftY := S.C.val * castZ[ℂ] y

def liftZ := L.sense S.ℓ * castZ[ℂ] z

def dx (x : L.XDir ℤ) (f : GL L.V L.Zn) : L.XDir L.Zn :=
  S.turn.val * castZ[L.Zn] x * f.val

def HB := L.hBlock (S.lin a)

def XB (u : L.YDir L.Zn) :=
  L.xBlock S.p (S.turn.val * castZ[L.Zn] x * u) (S.shear x)

def YB := L.yBlock (S.liftY y)

def ZB := L.zBlock S.p (S.turn.val * castZ[L.Zn] z) (S.liftZ z)

lemma lin_one : S.lin 1 = 1 := by simp [lin]

lemma lin_mul : S.lin (a * b) = S.lin a * S.lin b := by
  simp [lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma shear_mul : S.shear (x * a.val) = S.shear x * S.lin a := by
  simp [shear, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma liftY_mul : S.liftY (a.val * y) = S.lin a * S.liftY y := by
  simp [liftY, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma liftZ_mul : S.liftZ (x * y) = S.shear x * S.liftY y := by
  simp [liftZ, shear, liftY, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

@[simp] lemma HB_one : S.HB 1 = 1 := by simp [HB, lin_one]

lemma HB_mul : S.HB a * S.HB b = S.HB (a * b) := by
  rw [HB, HB, HB, hBlock_mul, lin_mul]

@[simp] lemma YB_zero : S.YB 0 = 1 := by simp [YB, liftY]

lemma YB_mul : S.YB y * S.YB y' = S.YB (y + y') := by
  simp [YB, liftY, yBlock_mul, Matrix.map_add, Matrix.mul_add]

variable (u : L.YDir L.Zn)

@[simp] lemma XB_zero : S.XB 0 u = 1 := by simp [XB, shear, L.xBlock_zero S.padRep]

lemma XB_mul : S.XB x u * S.XB x' u = S.XB (x + x') u := by
  simp [XB, shear, Matrix.map_add, Matrix.mul_add, Matrix.add_mul, xBlock_mul, S.padRep]

lemma XB_YB :
    S.XB x (u + castZ[L.Zn] y) * S.YB y =
      S.YB y * S.XB x u * S.ZB (x * y) := by
  unfold XB YB ZB
  rw [Matrix.mul_add, Matrix.map_mul, liftZ_mul]
  rw [← Matrix.mul_assoc S.turn.val _ (castZ[L.Zn] y)]
  apply xBlock_yBlock
  exact S.padRep

lemma ZB_XB : S.ZB z * S.XB x u = S.XB x u * S.ZB z := by
  apply zBlock_xBlock
  exact S.padRep

lemma XB_HB :
    S.XB x (castZ[L.Zn] a.val * u) * S.HB a = S.HB a * S.XB (x * a.val) u := by
  unfold XB HB
  rw [xBlock_hBlock, Matrix.map_mul, shear_mul]
  simp only [Matrix.mul_assoc]

lemma HB_YB :
    S.HB a * S.YB y = S.YB (a.val * y) * S.HB a := by
  unfold HB YB
  rw [hBlock_yBlock, liftY_mul]

end System

def dy (f : GL L.V L.Zn) (y : L.YDir ℤ) :=
  f⁻¹.val * castZ[L.Zn] y

def permY (F : H → GL L.V L.Zn) (y : L.YDir ℤ) :=
  L.advY fun h => L.dy (F h) y

namespace System
variable {L} (S : System L) (F : H → GL L.V L.Zn)
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)

def permX :=
  L.advX fun h => S.dx x (F h)

variable [DecidableEq H]

/-- Exact shear command. -/
def X : Matrix (L.State H) (L.State H) ℂ :=
  L.rawX S.p (fun h => S.dx x (F h)) (S.shear x)

/-- Exact translation command. -/
def Y : Matrix (L.State H) (L.State H) ℂ :=
  L.rawY (fun h => L.dy (F h) y) (S.liftY y)

/-- Exact central command. -/
def Z (H : Type) [DecidableEq H] (z : L.ZDir ℤ) : Matrix (L.State H) (L.State H) ℂ :=
  blockDiagonal fun _ => S.ZB z

/-- Reference ideal motion. -/
def refH (g : Equiv.Perm H) : Matrix (L.State H) (L.State H) ℂ :=
  route (L.advH g) fun _ => S.HB a

lemma X_eq :
    S.X F x = route (S.permX F x) fun s =>
      S.XB x ((F s.2).val * s.1.2) := by
  simp only [X, rawX, permX, XB, dx, Matrix.mul_assoc]

lemma Y_eq :
    S.Y F y = route (L.permY F y) fun _ => S.YB y := rfl

@[simp] lemma X_zero : S.X F 0 = 1 := by
  have h : (S.permX F 0 : L.Shell H → _) = id := funext fun s => by simp [permX, dx]
  simp only [X_eq, h, XB_zero, route_one]

@[simp] lemma Y_zero : S.Y F 0 = 1 := by
  have h : (L.permY F 0 : L.Shell H → _) = id := funext fun s => by simp [permY, dy]
  simp only [Y_eq, h, YB_zero, route_one]

@[simp] lemma refH_one : S.refH 1 (1 : Equiv.Perm H) = 1 := by
  unfold refH
  simp only [HB_one]
  exact route_one

variable [Fintype H]

lemma refH_mul (g g' : Equiv.Perm H) :
    S.refH a g * S.refH b g' = S.refH (a * b) (g * g') := by
  simp only [refH, route_mul, HB_mul]
  rfl

lemma X_mul : S.X F x * S.X F x' = S.X F (x + x') := by
  rw [X_eq, X_eq, route_mul, X_eq]
  have e : S.permX F x ∘ S.permX F x' = S.permX F (x + x') := by
    funext s
    simp [permX, dx, Matrix.map_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
  exact congrArg _ (funext fun _ => S.XB_mul ..)

lemma Y_mul : S.Y F y * S.Y F y' = S.Y F (y + y') := by
  rw [Y_eq, Y_eq, route_mul, Y_eq, YB_mul]
  have e : L.permY F y ∘ L.permY F y' = L.permY F (y + y') := by
    funext s
    simp [permY, dy, Matrix.map_add, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]

lemma X_Y :
    S.X F x * S.Y F y = S.Y F y * S.X F x * S.Z H (x * y) := by
  rw [X_eq, Y_eq, route_mul, route_mul, Z, route_mul_blockDiagonal,
    show S.permX F x ∘ L.permY F y = L.permY F y ∘ S.permX F x from rfl]
  refine congrArg _ (funext fun s => ?_)
  change S.XB x ((F s.2).val * (s.1.2 + ((F s.2)⁻¹.val * castZ[L.Zn] y))) * _ = _
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, XB_YB]

lemma commutator :
    S.X F (-x) * S.Y F (-y) * (S.X F x * S.Y F y) = S.Z H (x * y) := by
  rw [S.X_Y F x y, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (S.Y F (-y)), Y_mul, neg_add_cancel, Y_zero, Matrix.mul_one,
    X_mul, neg_add_cancel, X_zero, Matrix.one_mul]

lemma refH_Y (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = castZ[L.Zn] a.val * (F i).val) :
    S.refH a g * S.Y F y = S.Y F (a.val * y) * S.refH a g := by
  rw [Y_eq, Y_eq, refH, route_mul, route_mul, HB_YB]
  suffices L.advH g ∘ L.permY F y = L.permY F (a.val * y) ∘ L.advH g by rw [this]
  funext s
  suffices L.dy (F s.2) y = L.dy (F (g s.2)) (a.val * y) by
    simp only [Function.comp_apply, permY, advY_apply, advH_apply, this]
  rw [dy, dy, Matrix.map_mul]
  have e : castZ[L.Zn] a.val = (F (g s.2)).val * (F s.2)⁻¹.val := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (F (g s.2))⁻¹.val, Units.inv_mul, Matrix.one_mul]

lemma refH_Y_inv (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = castZ[L.Zn] a.val * (F i).val) :
    S.refH a g * S.Y F y * S.refH a⁻¹ g⁻¹ = S.Y F (a.val * y) := by
  rw [S.refH_Y F a y g h, Matrix.mul_assoc, refH_mul,
    mul_inv_cancel, mul_inv_cancel, refH_one, Matrix.mul_one]

end System

/-! A general motion used for tiled gates: the scalar wire on H,
with a linear action attached to each edge. -/

namespace System
variable {L} (S : System L)
variable (c : Matrix H H ℂ) (a : H → H → GL L.V ℤ)

def bare : Matrix (H × L.Leaf) (H × L.Leaf) ℂ :=
  .of fun j i => c j.1 i.1 * L.book.H (1 ⊗ₖ S.lin (a j.1 i.1)) j.2 i.2

def wire := L.inflate (S.bare c a)

lemma blockAt_wire (t s : L.Shell H) :
    blockAt (S.wire c a) t s =
      if t.1 = s.1 then c t.2 s.2 • S.HB (a t.2 s.2) else 0 := by
  ext ⟨j,u⟩ ⟨i,v⟩
  rw [blockAt_apply, wire, inflate_apply]
  by_cases he : t.1 = s.1
  · rw [ite_eq_left he]
    simp [bare, HB, hBlock, he, Matrix.one_apply]
  · rw [ite_eq_right he]
    simp [he]

lemma refH_wire [DecidableEq H] (g : Equiv.Perm H) (a : GL L.V ℤ) :
    S.refH a g = S.wire (basisMap ℂ g) (fun _ _ => a) := by
  refine block_ext ?_
  rintro ⟨xy',h'⟩ ⟨xy,h⟩
  rw [refH, blockAt_route, blockAt_wire]
  simp [basisMap_apply, ite_smul, ite_and]

end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
