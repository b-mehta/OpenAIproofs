module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Unitriangular matrices

An upper unitriangular matrix is determined by its entries strictly above the diagonal.
We construct the group law by decomposing a matrix into a leading principal block and
the last column. We also describe change of scalars, dilation and block sums.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra

/-- Upper unitriangular matrices. -/
structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0

namespace Unitriangular

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}

instance : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩

attribute [simp] diag_one

theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

@[ext] theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)

theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  ext i j
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']

/-- Strictly upper triangular indices. -/
abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Build from upper entries. -/
def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']

theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : ofUpper f i j = f ⟨(i, j), h⟩ :=
  dite_eq_left h

instance : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩

theorem one_apply_ne {i j} (h : i ≠ j) : (1 : Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h

theorem toMatrix_one : (1 : Unitriangular n R).toMatrix = 1 := rfl

instance : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }

theorem toMatrix_mul (x y : Unitriangular n R) : (x * y).toMatrix = x.toMatrix * y.toMatrix := rfl

theorem mul_apply (x y : Unitriangular n R) (i j) :
    (x * y) i j = ∑ k, x i k * y k j := rfl

instance : Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)

instance : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩

/-- Action on column vectors. -/
def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin

/-- Restrict to a leading principal submatrix. -/
def leadingBlock (h : m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1 : Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x * y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this, mul_zero]

section Column

/-- Last column, without its final 1. -/
def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)

theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl

@[simp] theorem lastCol_one : (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne

theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
    (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol := by
  funext i
  rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
  rfl

theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z i j) h

/-- Append the given last column. -/
def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]

@[simp] theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]

@[simp] theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]

@[simp] theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..

@[simp] theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..

end Column

theorem exists_inv (x : Unitriangular n R) : ∃ y, y * x = 1 := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy]⟩

instance : Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec

section Map

/-- Entrywise application of a ring map. -/
def map (f : R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
    below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply, mul_apply, map_sum, map_mul]

@[simp] theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    map f x i j = f (x i j) := rfl

end Map

section Scale

/-- Positive-weight dilation. No assumption that the parameter is a unit. -/
def scale (a : R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _ * (1 : Unitriangular n R) i j = _
    rw [one_apply_ne h.ne, mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h, zero_mul, mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h', mul_zero]
    rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
      mul_mul_mul_comm]

theorem scale_apply (a : R) (x : Unitriangular n R) (i j) :
    scale a x i j = a ^ (j.val - i.val) * x i j := rfl

@[simp] theorem scale_one (x : Unitriangular n R) : scale 1 x = x :=
  ext fun i j => by rw [scale_apply, one_pow, one_mul]

@[simp] theorem scale_zero (x : Unitriangular n R) : scale 0 x = 1 :=
  ext_lt fun i j h => by
    rw [scale_apply, zero_pow (by omega : j.val - i.val ≠ 0), zero_mul, one_apply_ne h.ne]

theorem map_scale (f : R →+* S) (a : R) (x : Unitriangular n R) :
    map f (scale a x) = scale (f a) (map f x) :=
  ext fun i j => by simp only [map_apply, scale_apply, map_mul, map_pow]

end Scale

end Unitriangular

end OAI.LinearAlgebra
