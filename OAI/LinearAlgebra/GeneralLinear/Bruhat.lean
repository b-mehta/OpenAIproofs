module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Block

section
-- merged from OAI.LinearAlgebra.GeneralLinear.Basic

/-! # Diagonal, permutation and inverse-transpose matrices -/

@[expose] public section
noncomputable section
open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev Gn (n : ℕ) (R : Type) [CommRing R] := GL (Fin n) R

namespace Gn

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

-- Wrappers. `Gn.map` sometimes needs explicit (n:=n).
abbrev map (f : R →+* S) : Gn n R →* Gn n S := GeneralLinearGroup.map f
def perm (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* Gn n R :=
  Matrix.permMatrixHom.toHomUnits

lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl

lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]

def diag : (Fin n → Rˣ) →* Gn n R := MonoidHom.toHomUnits {
  toFun a := diagonal fun i => (a i).val
  map_one' := diagonal_one
  map_mul' _ _ := (diagonal_mul_diagonal _ _).symm
}
@[simp] lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = diagonal (fun i => (a i).val) := rfl

def tinv : Gn n R ≃* Gn n R :=
  let t (g : Gn n R) : Gn n R := {
    val := g.invᵀ
    inv := g.valᵀ
    val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
    inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]
  }
  { toFun := t, invFun := t
    left_inv := fun _ => rfl, right_inv := fun _ => rfl
    map_mul' := fun g h => Units.ext <| transpose_mul h.inv g.inv }

@[simp] lemma val_tinv (g : Gn n R) : (tinv g).val = (g⁻¹).valᵀ := rfl
variable (f : R →+* S)

theorem map_perm (w : Equiv.Perm (Fin n)) :
    map f (perm R w) = perm S w := by
  ext i j
  simp [perm_apply, apply_ite f]

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end

end

section
-- merged from OAI.LinearAlgebra.GeneralLinear.Unitriangular

/-! # Unipotent subgroups from root patterns (strict partial orders) -/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

@[ext] structure Pattern (n : ℕ) where
  lt : Fin n → Fin n → Prop
  irrefl (i) : ¬lt i i
  trans {i j k} : lt i j → lt j k → lt i k

namespace Pattern

variable {m n : ℕ} (r : Pattern n)

lemma ne {i j} (h : r.lt i j) : i ≠ j := by rintro rfl; exact r.irrefl _ h

def ofLT {ι : Type*} [Preorder ι] (f : Fin n → ι) : Pattern n where
  lt i j := f i < f j
  irrefl _ := lt_irrefl _
  trans := lt_trans

def full (n : ℕ) : Pattern n := ofLT id

@[simp] lemma full_lt (i j) : (full n).lt i j ↔ i < j := .rfl

def op : Pattern n where
  lt i j := r.lt j i
  irrefl := r.irrefl
  trans h h' := r.trans h' h

def rank (i) := ({j | r.lt j i} : Set (Fin n)).ncard

lemma rank_lt {i j} (h : r.lt i j) : r.rank i < r.rank j :=
  Set.ncard_lt_ncard ⟨fun _ h' => r.trans h' h, fun e => r.irrefl _ (e h)⟩

lemma wellFounded : WellFounded r.lt :=
  Subrelation.wf (fun {_ _} => r.rank_lt) (measure r.rank).wf

open Classical in
def between (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => r.lt i k ∧ r.lt k j

@[simp] lemma mem_between (i j k) : k ∈ r.between i j ↔ r.lt i k ∧ r.lt k j := by simp [between]

lemma between_empty {i j} (h : ¬r.lt i j) : r.between i j = ∅ := by
  ext k; simp; exact fun x y => h (r.trans x y)

variable {R : Type} [CommRing R]

def Fits (A : Mat n n R) : Prop :=
  ∀ ⦃i j⦄, ¬r.lt i j → A i j = (1 : Mat n n R) i j

lemma fits_one : r.Fits (1 : Mat n n R) := fun _ _ _ => rfl

namespace Fits

variable {r} {A B : Mat n n R}

lemma diag (ha : r.Fits A) (i) : A i i = 1 := by rw [ha (r.irrefl i), one_apply_eq]

private lemma prod_aux (ha : r.Fits A) (i j)
    (hb : ∀ k, r.lt i k → ¬r.lt k j → B k j = (1 : Mat n n R) k j) :
    (A * B) i j =
    A i j + B i j - (1 : Mat n n R) i j + ∑ k ∈ r.between i j, A i k * B k j := by
  have : A * B = A + B - 1 + (A - 1) * (B - 1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [this, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  classical
  rw [between, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  split
  next h => simp [r.ne h.1, r.ne h.2]
  next h =>
    by_cases l : r.lt i k
    · rw [hb k l (fun l' => h ⟨l, l'⟩), sub_self, mul_zero]
    · rw [ha l, sub_self, zero_mul]

lemma mul (ha : r.Fits A) (hb : r.Fits B) : r.Fits (A * B) := by
  intro i j h
  rw [ha.prod_aux i j (fun _ _ l => hb l), ha h, hb h, r.between_empty h]; simp

lemma of_mul (ha : r.Fits A) (hab : r.Fits (A * B)) : r.Fits B := by
  intro i j
  induction i using r.op.wellFounded.induction with
  | h i ih =>
    intro hij
    have t := ha.prod_aux (B := B) i j ih
    rw [hab hij, ha hij, r.between_empty hij] at t
    simpa using t.symm

lemma det (ha : r.Fits A) : A.det = 1 := by
  have h : BlockTriangular A r.rank := by
    intro i j hij
    rw [ha (fun l => lt_asymm hij (r.rank_lt l))]
    exact one_apply_ne (ne_of_apply_ne _ hij.ne')
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : A.toSquareBlock r.rank a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change r.rank i = a at hi; change r.rank j = a at hj
    rw [Matrix.one_apply]
    change A i j = _
    rw [ha (fun l => (r.rank_lt l).ne (hi.trans hj.symm))]
    simp [Matrix.one_apply]
  rw [this, det_one]

end Fits

def grp (R : Type) [CommRing R] : Subgroup (Gn n R) where
  carrier := {g | r.Fits g.val}
  one_mem' := r.fits_one
  mul_mem' := Fits.mul
  inv_mem' {g} h := Fits.of_mul h (by rw [Units.mul_inv]; exact r.fits_one)

lemma mem_grp (g : Gn n R) : g ∈ r.grp R ↔ r.Fits g.val := .rfl

end Pattern

namespace Gn
variable {m n : ℕ} {R : Type} [CommRing R]

abbrev N (n : ℕ) (R : Type) [CommRing R] := (Pattern.full n).grp R

lemma mem_N (g : Gn n R) :
    g ∈ N n R ↔ ∀ ⦃i j⦄, j ≤ i → g i j = (1 : Mat n n R) i j := by
  simp [N, Pattern.mem_grp, Pattern.Fits]

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end

end

/-!
# Gaussian elimination and Bruhat decomposition

A single pivoting lemma underlies Bruhat, Cartan and Iwasawa (finite place).
For a pair of row/column operation groups with suitable pivot criterion,
reduce any rectangular matrix to a weighted partial permutation matrix.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear.Elimination
variable {F : Type} [Field F] {m n : ℕ}

/-- Shear clearing a column or row (after transpose). -/
def op (i : Fin m) (z : Fin m → F) : Mat m m F :=
  of fun r c => if c = i ∧ r ≠ i then z r else 0

lemma op_apply (i : Fin m) (z : Fin m → F) (r c : Fin m) :
    op i z r c = if c = i ∧ r ≠ i then z r else 0 := rfl

lemma op_mul (i : Fin m) (z : Fin m → F) (A : Mat m n F) (r c) :
    (op i z * A) r c = if r = i then 0 else z r * A i c := by
  by_cases h : r = i <;> simp [Matrix.mul_apply, op_apply, h]

lemma op_sq (i : Fin m) (z : Fin m → F) : op i z * op i z = 0 := by
  ext; simp [op_mul, op_apply]

def left (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn m F :=
  let x := op i (fun r => A r j / A i j)
  ⟨1 - x, 1 + x, by simp [mul_add, sub_mul, x, op_sq], by simp [mul_sub, add_mul, x, op_sq]⟩

def right (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn n F :=
  Gn.tinv ((left Aᵀ j i)⁻¹)

lemma val_left (A : Mat m n F) (i j) :
    (left A i j).val = 1 - op i (fun r => A r j / A i j) := rfl

lemma val_left_inv (A : Mat m n F) (i j) :
    ((left A i j)⁻¹).val = 1 + op i (fun r => A r j / A i j) := rfl

lemma val_right (A : Mat m n F) (i j) :
    (right A i j).val = 1 - (op j fun c => A i c / A i j)ᵀ := by
  simp only [right, Gn.val_tinv, inv_inv, val_left, transpose_sub, transpose_one, transpose_apply]

def clearPivot (A : Mat m n F) (i : Fin m) (j : Fin n) : Mat m n F :=
  (left A i j).val * A * (right A i j).val

lemma mul_transpose_op (A : Mat m n F) (j : Fin n) (z : Fin n → F) (r c) :
    (A * (op j z)ᵀ) r c = if c = j then 0 else z c * A r j := by
  rw [← transpose_apply (A * (op j z)ᵀ) c r, transpose_mul, transpose_transpose, op_mul, transpose_apply]

lemma clearPivot_apply {A : Mat m n F} {i j} (h : A i j ≠ 0) (r c) :
    clearPivot A i j r c =
    if r = i ∧ c = j then A i j else A r c - (A r j * A i c / A i j) := by
  rw [clearPivot, val_left, val_right, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one]
  simp only [Matrix.sub_apply, op_mul, mul_transpose_op]
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, h]
  field_simp

structure Isolated (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  row : ∀ ⦃c⦄, c ≠ j → A i c = 0
  col : ∀ ⦃r⦄, r ≠ i → A r j = 0

structure Bad (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  not_iso : ¬ Isolated A i j

variable {A : Mat m n F} {i r : Fin m} {j c : Fin n}

lemma Bad.row (h : Bad A i j) (hc : A i c ≠ 0) : Bad A i c :=
  if e : j = c then e ▸ h else ⟨hc, fun hi => h.ne (hi.row e)⟩
lemma Bad.col (h : Bad A i j) (hr : A r j ≠ 0) : Bad A r j :=
  if e : i = r then e ▸ h else ⟨hr, fun hi => h.ne (hi.col e)⟩

lemma isolated_clearPivot (h : A i j ≠ 0) : Isolated (clearPivot A i j) i j :=
  ⟨by simpa [clearPivot_apply h], fun _ hc => by simp [clearPivot_apply h, hc, h],
    fun _ hr => by simp [clearPivot_apply h, hr, h]⟩

lemma clearPivot_preserves (h : Bad A i j) (hrc : Isolated A r c) :
    Isolated (clearPivot A i j) r c := by
  have hr : i ≠ r := by
    rintro rfl; exact (h.row hrc.ne).not_iso hrc
  have hc : j ≠ c := by
    rintro rfl; exact (h.col hrc.ne).not_iso hrc
  constructor
  · simpa [clearPivot_apply h.ne, hr.symm, hrc.row hc] using hrc.ne
  · intro c' hc'
    simp [clearPivot_apply h.ne, hr.symm, hrc.row hc, hrc.row hc']
  · intro r' hr'
    simp [clearPivot_apply h.ne, hc.symm, hrc.col hr, hrc.col hr']

def Reduced (A : Mat m n F) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → Isolated A i j

def Pivotable (H : Subgroup (Gn m F)) (K : Subgroup (Gn n F)) : Prop :=
  ∀ A : Mat m n F, (∃ i j, Bad A i j) →
    ∃ i j, Bad A i j ∧ left A i j ∈ H ∧ right A i j ∈ K

lemma Pivotable.exists_reduced {H : Subgroup (Gn m F)} {K : Subgroup (Gn n F)}
    (h : Pivotable H K) (A : Mat m n F) :
    ∃ x ∈ H, ∃ y ∈ K, Reduced (x.val * A * y.val) := by
  let s (B : Mat m n F) : Set (Fin m × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ K, t = s (x.val * A * y.val)}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, K.one_mem, rfl⟩
  let B := x.val * A * y.val
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := h B ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, K.mul_mem hy hR, by
      simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B i j) ⊆ s B :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma exists_perm_term (g : Gn n F) : ∃ w : Equiv.Perm (Fin n), ∀ j, g (w j) j ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, fun j h0 => hw ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => g (w i) i) (Finset.mem_univ j) h0, smul_zero]

lemma Reduced.monomial {g : Gn n F} (h : Reduced g.val) :
    ∃ a w, g = Gn.diag a * Gn.perm F w := by
  obtain ⟨w, hw⟩ := exists_perm_term g
  refine ⟨fun i => Units.mk0 _ (hw (w.symm i)), w, Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, Gn.val_diag, diagonal_mul, Gn.perm_apply]
  split
  next e => simp [e]
  next e => rw [mul_zero]; exact (h (hw j)).col e

lemma Pivotable.decomp {H K : Subgroup (Gn n F)} (h : Pivotable H K) (g : Gn n F) :
    ∃ x ∈ H, ∃ y ∈ K, ∃ a w, g = x * Gn.diag a * Gn.perm F w * y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_reduced g.val
  obtain ⟨a, w, he⟩ := Reduced.monomial (g := x*g*y) hxy
  exact ⟨_, H.inv_mem hx, _, K.inv_mem hy, a, w, by rw [mul_assoc _ (Gn.diag a), ← he]; simp [mul_assoc]⟩

lemma left_mem_N (hi : ∀ r, i < r → A r j = 0) : left A i j ∈ Gn.N m F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_left, Matrix.sub_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hi r (lt_of_le_of_ne hs h.symm)]
  · simp

lemma right_mem_N (hj : ∀ c, c < j → A i c = 0) : right A i j ∈ Gn.N n F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_right, Matrix.sub_apply, transpose_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hj s (lt_of_le_of_ne hs h)]
  · simp

lemma exists_best {α : Type} [LinearOrder α] (f : Fin m → Fin n → α)
    (h : ∃ i j, Bad A i j) :
    ∃ i j, Bad A i j ∧
      (∀ r, A r j ≠ 0 → f r j ≤ f i j) ∧ (∀ c, A i c ≠ 0 → f i c ≤ f i j) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨⟨i, j⟩, hij, hb⟩ := Set.exists_max_image {ij : Fin m × Fin n | Bad A ij.1 ij.2}
    (fun ij => f ij.1 ij.2) (Set.toFinite _) ⟨(i, j), h⟩
  change Bad A i j at hij
  exact ⟨i, j, hij, fun r h => hb (r, j) (hij.col h), fun c h => hb (i, c) (hij.row h)⟩

lemma pivotable_N {K : Subgroup (Gn n F)} {α : Type} [LinearOrder α]
    (f : Mat m n F → Fin m → Fin n → α)
    (hf : ∀ A i j, A i j ≠ 0 → (∀ c, A i c ≠ 0 → f A i c ≤ f A i j) → right A i j ∈ K) :
    Pivotable (Gn.N m F) K := by
  intro A h
  obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => toLex (i, f A i j)) h
  refine ⟨i, j, hij, left_mem_N ?_, hf _ _ _ hij.ne ?_⟩
  · intro r hr
    by_contra hn
    rcases Prod.Lex.le_iff.mp (hL r hn) with h|⟨h, -⟩
    · exact hr.not_gt h
    · exact hr.ne' h
  · intro c hc
    simpa [Prod.Lex.le_iff] using hR c hc

lemma pivotable_bruhat : Pivotable (Gn.N m F) (Gn.N n F) :=
  pivotable_N (fun _ _ j => OrderDual.toDual j) fun _ _ _ _ h =>
    right_mem_N fun c hc => by_contra fun hn => hc.not_ge (h c hn)

end OAI.LinearAlgebra.GeneralLinear.Elimination

namespace OAI.LinearAlgebra.GeneralLinear.Gn
variable {F : Type} [Field F] {n : ℕ}

/-- Bruhat decomposition over any field. -/
theorem bruhat (g : Gn n F) :
    ∃ x ∈ N n F, ∃ y ∈ N n F, ∃ a w, g = x * diag a * perm F w * y :=
  Elimination.pivotable_bruhat.decomp g

end OAI.LinearAlgebra.GeneralLinear.Gn
