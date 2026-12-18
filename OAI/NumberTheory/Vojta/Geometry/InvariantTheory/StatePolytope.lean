module

public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
public import OAI.LinearAlgebra.GeneralLinear.Bruhat
public import OAI.NumberTheory.Transcendence.Shared.TensorPower
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology

section
-- merged from OAI.NumberTheory.Vojta.Geometry.InvariantTheory.Matrices

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear

variable {n : ℕ}

/-! ## Upper block and block diagonal group -/

variable {α : Type} [LinearOrder α]

def par (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) where
  carrier := {g | g.val.BlockTriangular w}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' := by
    intro g h
    change BlockTriangular g⁻¹.val w
    simpa using blockTriangular_inv_of_blockTriangular (M := g.val) h

def levi (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) :=
  par R w ⊓ par R (OrderDual.toDual ∘ w)

section

variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}

lemma mem_par : g ∈ par R w ↔ ∀ ⦃i j⦄, w j < w i → g i j = 0 := Iff.rfl

lemma mem_levi : g ∈ levi R w ↔ ∀ ⦃i j⦄, w i ≠ w j → g i j = 0 :=
  ⟨fun ⟨h, k⟩ _ _ hij => hij.lt_or_gt.elim (fun h' => mem_par.mp k h') (fun h' => mem_par.mp h h'),
    fun h => ⟨mem_par.mpr fun _ _ h' => h h'.ne', mem_par.mpr fun _ _ h' => h h'.ne'⟩⟩

lemma diag_mem_levi (u : Fin n → Rˣ) : Gn.diag u ∈ levi R w :=
  mem_levi.mpr fun _ _ h => diagonal_apply_ne _ (ne_of_apply_ne _ h)

lemma map_mem_par (h : g ∈ par R w) (f : R →+* S) : Gn.map f g ∈ par S w :=
  BlockTriangular.map f h

lemma map_mem_levi (h : g ∈ levi R w) (f : R →+* S) : Gn.map f g ∈ levi S w :=
  ⟨map_mem_par h.1 f, map_mem_par h.2 f⟩

lemma N_le_par (hw : Monotone w) : Gn.N n R ≤ par R w := by
  intro g hg
  refine mem_par.mpr fun i j hij => ?_
  have h := hw.reflect_lt hij
  exact ((Gn.mem_N g).mp hg h.le).trans (Matrix.one_apply_ne h.ne')

end

/-! ## Lifting invertible matrices -/

lemma mem_range_gn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : Gn n S) :
    g ∈ (Gn.map f).range ↔
      (∀ i j, g i j ∈ Set.range f) ∧ (∀ i j, g⁻¹ i j ∈ Set.range f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨_, rfl⟩, fun i j => ⟨_, rfl⟩⟩
  · rintro ⟨h, h'⟩
    choose x hx using h
    choose y hy using h'
    have X : (of x).map f = g.val := Matrix.ext hx
    have Y : (of y).map f = g⁻¹.val := Matrix.ext hy
    have XY : of x * of y = 1 := map_injective hf (by simp [X, Y])
    have YX : of y * of x = 1 := map_injective hf (by simp [X, Y])
    exact ⟨⟨_, _, XY, YX⟩, Units.ext X⟩

variable {K : Type} [Field K]

def glInt (n : ℕ) (O : ValuationSubring K) : Subgroup (Gn n K) :=
  (Gn.map O.subtype).range

lemma mem_glInt {O : ValuationSubring K} {g : Gn n K} :
    g ∈ glInt n O ↔ (∀ i j, g i j ∈ O) ∧ (∀ i j, g⁻¹ i j ∈ O) := by
  simpa [glInt] using mem_range_gn_map O.subtype Subtype.val_injective g

lemma tinv_mem_glInt {O : ValuationSubring K} {g : Gn n K} (h : g ∈ glInt n O) :
    Gn.tinv g ∈ glInt n O := by
  rw [mem_glInt] at *
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

lemma perm_mem_glInt (O : ValuationSubring K) (p : Equiv.Perm (Fin n)) :
    Gn.perm K p ∈ glInt n O := by
  have a (q : Equiv.Perm (Fin n)) (i j) : Gn.perm K q i j ∈ O := by
    rw [Gn.perm_apply]
    split <;> simp
  rw [mem_glInt, ← map_inv]
  exact ⟨a _, a _⟩

open Elimination

private lemma left_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ r, A r j ≠ 0 → O.valuation (A r j) ≤ O.valuation (A i j)) :
    left A i j ∈ glInt n O := by
  have h1 (a b : Fin n) : (1 : Mat n n K) a b ∈ O := by
    simp [Matrix.one_apply]; split <;> simp
  have h2 (a b) : op i (fun r => A r j / A i j) a b ∈ O := by
    rw [op_apply]
    split
    · by_cases h' : A a j = 0
      · simp [h']
      rw [← O.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h0))]
      exact h _ h'
    · simp
  rw [mem_glInt, val_left, val_left_inv]
  exact ⟨fun a b => O.sub_mem (h1 ..) (h2 ..), fun a b => add_mem (h1 ..) (h2 ..)⟩

private lemma right_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ c, A i c ≠ 0 → O.valuation (A i c) ≤ O.valuation (A i j)) :
    right A i j ∈ glInt n O :=
  tinv_mem_glInt ((glInt n O).inv_mem (left_mem_glInt O (A := Aᵀ) (i := j) (j := i) h0 h))

lemma iwasawa (O : ValuationSubring K) (g : Gn n K) :
    ∃ x ∈ par K id, ∃ y ∈ glInt n O, g = x * y := by
  have piv : Pivotable (Gn.N n K) (glInt n O) :=
    pivotable_N (fun A i j => O.valuation (A i j)) (fun _ _ _ => right_mem_glInt O)
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := piv.decomp g
  exact ⟨_, (par K id).mul_mem (N_le_par monotone_id hx) (diag_mem_levi u).1,
    _, (glInt n O).mul_mem (perm_mem_glInt O p) hy, mul_assoc ..⟩

private lemma elim_mem_levi {w : Fin n → α} {g : Gn n K} (h : g ∈ levi K w)
    {i j : Fin n} (hij : g i j ≠ 0) :
    left g.val i j ∈ levi K w ∧ right g.val i j ∈ levi K w := by
  rw [mem_levi] at h
  have e : w i = w j := by_contra fun hn => hij (h hn)
  constructor <;> refine mem_levi.mpr fun a b hne => ?_
  · rw [val_left, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), op_apply]
    split
    · rename_i hb
      have ha : w a ≠ w j := by simpa [hb.1, e] using hne
      rw [h ha, zero_div, sub_zero]
    · exact sub_zero _
  · rw [val_right, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), transpose_apply, op_apply]
    split
    · rename_i ha
      have hb : w i ≠ w b := by simpa [ha.1, e] using hne
      rw [h hb, zero_div, sub_zero]
    · exact sub_zero _

private lemma reduced_inside (G H : Subgroup (Gn n K)) (hHG : H ≤ G)
    (piv : ∀ A ∈ G, (∃ i j, Bad A.val i j) →
      ∃ i j, Bad A.val i j ∧ left A.val i j ∈ H ∧ right A.val i j ∈ H)
    {g : Gn n K} (hg : g ∈ G) :
    ∃ x ∈ H, ∃ y ∈ H, Reduced (x * g * y).val := by
  let s (B : Mat n n K) : Set (Fin n × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ H, t = s (x * g * y).val}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  let B := x * g * y
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := piv B (G.mul_mem (G.mul_mem (hHG hx) hg) (hHG hy))
    ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B.val i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, H.mul_mem hy hR, by simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B.val i j) ⊆ s B.val :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma cartan {w : Fin n → α} (O : ValuationSubring K)
    {g : Gn n K} (h : g ∈ levi K w) :
    ∃ x ∈ levi K w ⊓ glInt n O, ∃ y ∈ levi K w ⊓ glInt n O,
      ∃ u, g = x * Gn.diag u * y := by
  let G := levi K w
  let H := G ⊓ glInt n O
  obtain ⟨x, hx, y, hy, r⟩ := reduced_inside G H inf_le_left (by
    intro A hA bad
    obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => O.valuation (A i j)) bad
    have l := elim_mem_levi hA hij.ne
    exact ⟨i, j, hij, ⟨l.1, left_mem_glInt _ hij.ne hL⟩, ⟨l.2, right_mem_glInt _ hij.ne hR⟩⟩) h
  obtain ⟨u, p, e⟩ := r.monomial
  have hP : Gn.perm K p ∈ G := (G.mul_mem_cancel_left (diag_mem_levi u)).mp
    (e ▸ G.mul_mem (G.mul_mem hx.1 h) hy.1)
  exact ⟨_, H.inv_mem hx, _, H.mul_mem ⟨hP, perm_mem_glInt ..⟩ (H.inv_mem hy), u, by
    rw [mul_assoc, ← mul_assoc (Gn.diag _), ← e, mul_inv_cancel_right, inv_mul_cancel_left]⟩

/-! ## Bases torsor -/

section

variable {E : Type} [AddCommGroup E] [Module K E]

def changeMatrix (e b : Basis (Fin n) K E) : Gn n K :=
  ⟨e.toMatrix b, b.toMatrix e,
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩

lemma changeMatrix_mul (a b c : Basis (Fin n) K E) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  Units.ext (Basis.toMatrix_mul_toMatrix ..)

lemma changeMatrix_surj (e : Basis (Fin n) K E) (g : Gn n K) :
    ∃ b, changeMatrix e b = g := by
  let A := g.val
  have h : IsUnit A.det := g.isUnit.map Matrix.detMonoidHom
  refine ⟨e.map (Matrix.toLinearEquiv e A h), Units.ext ?_⟩
  change e.toMatrix _ = A
  refine Eq.trans ?_ (LinearMap.toMatrix_toLin e e A)
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
  rfl

lemma triangulate (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O) := by
  obtain ⟨x, hx, y, hy, he⟩ := iwasawa O (changeMatrix e b)
  obtain ⟨c, rfl⟩ := changeMatrix_surj e x
  obtain rfl : changeMatrix c b = y :=
    mul_left_cancel ((changeMatrix_mul e c b).trans he)
  rw [mem_glInt] at hy
  exact ⟨c, fun _ _ h => mem_par.mp hx h, fun j k => hy.1 k j, fun j k => hy.2 k j⟩

end

/-! ## Normalizing a flag representative -/

lemma flag_normal_form {w : Fin n → α} (hw : Monotone w) (g : Gn n K) :
    ∃ x ∈ Gn.N n K, ∃ p, ∃ y ∈ par K w,
      g = x * Gn.perm K p * y := by
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := Gn.bruhat g
  let v : Fin n → Kˣ := u ∘ p
  have e : Gn.diag u * Gn.perm K p = Gn.perm K p * Gn.diag v := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Gn.val_diag, Gn.val_diag, diagonal_mul, mul_diagonal,
      Gn.perm_apply]
    split
    · subst i
      rw [mul_one, one_mul]
      rfl
    · rw [mul_zero, zero_mul]
  refine ⟨x, hx, p, _, (par K w).mul_mem (diag_mem_levi v).1 (N_le_par hw hy), ?_⟩
  rw [mul_assoc x _ (Gn.perm K p), e, ← mul_assoc x _ (Gn.diag v), mul_assoc]

/-! ## Character on a Levi subgroup -/

section

variable {R S : Type} [CommRing R] [CommRing S]

/-- The block of `A` at weight `k`. -/
def atWeight (w : Fin n → ℕ) (A : Mat n n R) (k : ℕ) :
    Matrix {i // w i = k} {i // w i = k} R :=
  A.submatrix Subtype.val Subtype.val

lemma atWeight_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) (k : ℕ) :
    atWeight w (g.val * B) k = atWeight w g.val k * atWeight w B k := by
  ext i j
  rw [atWeight, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have h : w i ≠ w l := fun he => hl ⟨⟨l, he.symm.trans i.2⟩, rfl⟩
    rw [mem_levi.mp hg h, zero_mul]
  · intro
    rfl

/-- Block-determinant character, multiplicative on the Levi of weight `w`. -/
def charOne (w : Fin n → ℕ) (A : Mat n n R) : R :=
  ∏ k ∈ Finset.univ.image w, (atWeight w A k).det ^ k

lemma charOne_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) :
    charOne w (g.val * B) = charOne w g.val * charOne w B := by
  simp only [charOne, atWeight_mul hg, det_mul, mul_pow, Finset.prod_mul_distrib]

lemma charOne_of_upper (w : Fin n → ℕ) {A : Mat n n R}
    (h : A.BlockTriangular id) :
    charOne w A = ∏ i, (A i i) ^ w i := by
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to
    (g := w) (t := Finset.univ.image w) (fun i hi => Finset.mem_image_of_mem w hi) _)
  unfold charOne
  refine Finset.prod_congr rfl fun k _ => ?_
  have h' : (atWeight w A k).BlockTriangular id := fun _ _ hij => h hij
  rw [det_of_isUpperTriangular h', ← Finset.prod_pow,
    Finset.prod_subtype _ (p := fun i => w i = k) (by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun e : ℕ => (A i i) ^ e) i.2.symm

lemma charOne_one (w : Fin n → ℕ) : charOne w (1 : Mat n n R) = 1 := by
  simp [charOne_of_upper w blockTriangular_one]

lemma charOne_diag (w : Fin n → ℕ) (u : Fin n → Rˣ) :
    charOne w (Gn.diag u).val = ∏ i, (u i).val ^ w i := by
  simp [charOne_of_upper w (blockTriangular_diagonal _)]

lemma charOne_transpose (w : Fin n → ℕ) (A : Mat n n R) :
    charOne w Aᵀ = charOne w A := by
  unfold charOne
  exact Finset.prod_congr rfl fun k _ => congrArg (· ^ k) (det_transpose (atWeight w A k))

lemma map_charOne (f : R →+* S) (w : Fin n → ℕ) (A : Mat n n R) :
    f (charOne w A) = charOne w (A.map f) := by
  simp only [charOne, map_prod, map_pow, RingHom.map_det]
  rfl

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

end

section
-- merged from OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCoordinates

/-!
# Elementary tensor coordinate calculations

Preliminaries for the tensor certificate proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear OAI.NumberTheory.Transcendence.MatrixApprox

variable {ι : Type}

/-- Multi-index for tensor coordinates. -/
abbrev Tup (n : ι → ℕ) := ∀ i, Fin (n i)

/-- Coordinate index in a single factor. -/
abbrev Cell (n : ι → ℕ) := Σ i, Fin (n i)

abbrev Matrices (n : ι → ℕ) (R : Type) := ∀ i, Mat (n i) (n i) R

abbrev GLs (n : ι → ℕ) (R : Type) [CommRing R] := ∀ i, Gn (n i) R

abbrev Perms (n : ι → ℕ) := ∀ i, Equiv.Perm (Fin (n i))

abbrev Weight (n : ι → ℕ) := Cell n → ℚ

variable {n : ι → ℕ}

def permCell (p : Perms n) : Equiv.Perm (Cell n) := Equiv.sigmaCongrRight p

def permTup (p : Perms n) : Equiv.Perm (Tup n) := Equiv.piCongrRight p

/-- Currying a function defined on the cells. -/
def slot {A : Type} (w : Cell n → A) (i : ι) (j : Fin (n i)) : A := w ⟨i, j⟩

/-- Weights are increasing along each basis. -/
def Increasing {α : Type} [Preorder α] (w : Cell n → α) : Prop :=
  ∀ i, Monotone (slot w i)

variable {R S : Type} [CommRing R] [CommRing S]

def mats : GLs n R →* Matrices n R :=
  MonoidHom.piMap fun _ => Units.coeHom _

def permG (R : Type) [CommRing R] : Perms n →* GLs n R :=
  MonoidHom.piMap fun _ => Gn.perm R

lemma permG_apply (p : Perms n) (i : ι) : permG R p i = Gn.perm R (p i) := rfl

def mapG (f : R →+* S) : GLs n R →* GLs n S :=
  MonoidHom.piMap fun _ => Gn.map f

def diagG (u : Cell n → Rˣ) : GLs n R :=
  fun i => Gn.diag (slot u i)

def trG (g : GLs n R) : GLs n R :=
  fun i => Gn.tinv ((g i)⁻¹)

lemma trG_val (g : GLs n R) (i : ι) : (trG g i).val = (g i).valᵀ := rfl

def subgroups (H : ∀ i, Subgroup (Gn (n i) R)) : Subgroup (GLs n R) :=
  (Subgroup.pi Set.univ H).copy {g | ∀ i, g i ∈ H i} (by ext; simp [Subgroup.mem_pi])

section
variable {α : Type} [LinearOrder α]

def Par (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => par R (slot w i)

def Levi (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => levi R (slot w i)

variable {w : Cell n → α} {g : GLs n R}

lemma Levi_le_Par : Levi R w ≤ Par R w := fun _ h i => (h i).1

lemma diagG_mem_Levi (u : Cell n → Rˣ) : diagG u ∈ Levi R w :=
  fun _ => diag_mem_levi _

lemma trG_mem_Levi (hg : g ∈ Levi R w) : trG g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => mem_levi.mp (hg i) h.symm

lemma mapG_mem_Par (hg : g ∈ Par R w) (f : R →+* S) :
    mapG f g ∈ Par S w := fun i => map_mem_par (hg i) f

lemma mapG_mem_Levi (hg : g ∈ Levi R w) (f : R →+* S) :
    mapG f g ∈ Levi S w := fun i => map_mem_levi (hg i) f

lemma mem_Levi_of_mapG (f : R →+* S) (hf : Function.Injective f)
    (hg : mapG f g ∈ Levi S w) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => hf ((mem_levi.mp (hg i) h).trans (map_zero f).symm)

end

variable [Fintype ι]

/-! ## Weights -/

def wt {A : Type} [AddCommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∑ i, w ⟨i, j i⟩

lemma wt_perm {A : Type} [AddCommMonoid A] (w : Cell n → A) (p : Perms n) (j : Tup n) :
    wt (w ∘ permCell p) j = wt w (permTup p j) := rfl

def wtProd {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∏ i, w ⟨i, j i⟩

omit [Fintype ι] in
def count (j : Tup n) (a : Cell n) : ℕ := if a.snd = j a.fst then 1 else 0

omit [Fintype ι] in
def mark (j : Tup n) : Weight n := fun a => (count j a : ℚ)

lemma wtProd_count {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) :
    wtProd w j = ∏ a, w a ^ count j a := by
  simp [wtProd, Fintype.prod_sigma, count, pow_ite]

lemma dotProduct_mark (w : Weight n) (j : Tup n) :
    w ⬝ᵥ mark j = wt w j := by
  simp [dotProduct, wt, Fintype.sum_sigma, mark, count]

/-! ## Character -/

def character (w : Cell n → ℕ) (g : GLs n R) : R :=
  ∏ i, charOne (slot w i) (g i).val

section
variable {w : Cell n → ℕ} {g : GLs n R}

lemma character_mul (hg : g ∈ Levi R w) (h : GLs n R) :
    character w (g * h) = character w g * character w h := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => charOne_mul (hg i) _

lemma character_one (w : Cell n → ℕ) : character w (1 : GLs n R) = 1 := by
  simp [character, charOne_one]

lemma character_isUnit (hg : g ∈ Levi R w) : IsUnit (character w g) := by
  rw [isUnit_iff_exists_inv]
  exact ⟨_, by rw [← character_mul hg g⁻¹, mul_inv_cancel, character_one]⟩

lemma map_character (f : R →+* S) (w : Cell n → ℕ) (g : GLs n R) :
    f (character w g) = character w (mapG f g) := by
  simp only [character, map_prod, map_charOne]
  rfl

lemma character_trG (w : Cell n → ℕ) (g : GLs n R) :
    character w (trG g) = character w g := by
  simp [character, trG_val, charOne_transpose]

lemma character_diagG (w : Cell n → ℕ) (u : Cell n → Rˣ) :
    character w (diagG u) = ∏ a, (u a).val ^ w a := by
  simp only [character, diagG, charOne_diag, Fintype.prod_sigma]
  rfl

end

/-! ## Group action on tensors -/

def kron (g : GLs n R) : Matrix (Tup n) (Tup n) R := piKronecker (mats g)

lemma kron_apply (g : GLs n R) (j k : Tup n) :
    kron g j k = ∏ i, g i (j i) (k i) := rfl

lemma kron_mapG (f : R →+* S) (g : GLs n R) :
    kron (mapG f g) = (kron g).map f :=
  piKronecker_map (mats g) f

lemma kron_Par_ne {A : Type} [LinearOrder A] {w : Cell n → A} {g : GLs n R}
    (hg : g ∈ Par R w) {j k : Tup n} (h : kron g j k ≠ 0) (i : ι) :
    w ⟨i, j i⟩ ≤ w ⟨i, k i⟩ :=
  le_of_not_gt fun hn => h (Finset.prod_eq_zero (Finset.mem_univ i) (mem_par.mp (hg i) hn))

lemma wt_le_Par {w : Weight n} {g : GLs n R} (hg : g ∈ Par R w)
    {j k : Tup n} (h : kron g j k ≠ 0) :
    wt w j ≤ wt w k := Finset.sum_le_sum fun i _ => kron_Par_ne hg h i

lemma kron_diagG (u : Cell n → Rˣ) :
    kron (diagG u) = diagonal (wtProd (fun a => (u a).val)) :=
  piKronecker_diagonal (slot (fun a => (u a).val))

lemma kron_one : kron (1 : GLs n R) = 1 := piKronecker_one

section

variable [DecidableEq ι]

lemma kron_mul (g h : GLs n R) : kron (g * h) = kron g * kron h :=
  piKronecker_mul (mats g) (mats h)

/-- Coordinate change of basis. -/
def act (x : Tup n → R) (g : GLs n R) : Tup n → R :=
  x ᵥ* kron g

lemma act_apply (x : Tup n → R) (g : GLs n R) (k : Tup n) :
    act x g k = ∑ j, x j * kron g j k := rfl

lemma act_one (x : Tup n → R) : act x 1 = x := by simp [act, kron_one]

lemma act_mul (x : Tup n → R) (g h : GLs n R) :
    act x (g * h) = act (act x g) h := by rw [act, act, act, kron_mul, vecMul_vecMul]

lemma act_ne {x : Tup n → R} (hx : x ≠ 0) (g : GLs n R) : act x g ≠ 0 := by
  intro hn
  apply hx
  rw [← act_one x, ← mul_inv_cancel g, act_mul, hn, act, zero_vecMul]

lemma comp_act (f : R →+* S) (x : Tup n → R) (g : GLs n R) :
    f ∘ act x g = act (f ∘ x) (mapG f g) := by
  funext j
  simp only [Function.comp_apply, act, kron_mapG, RingHom.map_vecMul]

lemma act_diagG (x : Tup n → R) (u : Cell n → Rˣ) (j : Tup n) :
    act x (diagG u) j = x j * wtProd (fun a => (u a).val) j := by
  rw [act, kron_diagG, vecMul_diagonal]

lemma act_smul (c : R) (x : Tup n → R) (g : GLs n R) :
    act (c • x) g = c • act x g := smul_vecMul ..

lemma act_permG (x : Tup n → R) (p : Perms n) (k : Tup n) :
    act x (permG R p) k = x (permTup p k) := by
  rw [act_apply]
  have (j : Tup n) : kron (permG R p) j k = if j = permTup p k then 1 else 0 := by
    simp only [kron_apply, permG_apply, Gn.perm_apply, Fintype.prod_ite_zero,
      Finset.prod_const_one, funext_iff]
    rfl
  simp [this]

lemma lower_act_Par {w : Weight n} {x : Tup n → R} {r : ℚ} {g : GLs n R}
    (hg : g ∈ Par R w)
    (h : ∀ j, x j ≠ 0 → r ≤ wt w j)
    (k : Tup n) (hne : act x g k ≠ 0) : r ≤ wt w k := by
  rw [act_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h j (left_ne_zero_of_mul hj)).trans (wt_le_Par hg (right_ne_zero_of_mul hj))

end

/-! ## Coordinate-free bridge -/

section

variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable (e : ∀ i, Basis (Fin (n i)) K (E i))

def coords (t : MultilinearMap (RingHom.id K) E K) (j : Tup n) : K :=
  t fun i => e i (j i)

lemma coords_ne {t : MultilinearMap (RingHom.id K) E K} (ht : t ≠ 0) : coords e t ≠ 0 :=
  fun h => ht (Basis.ext_multilinear e (fun j => congrFun h j))

lemma act_coords [DecidableEq ι] (t : MultilinearMap (RingHom.id K) E K)
    (b : ∀ i, Basis (Fin (n i)) K (E i)) :
    act (coords e t) (fun i => changeMatrix (e i) (b i)) = coords b t := by
  funext k
  symm
  have h := t.map_sum (fun i j => (e i).repr (b i (k i)) j • e i j)
  simp only [Basis.sum_repr, MultilinearMap.map_smul_univ, smul_eq_mul] at h
  rw [coords, h, act_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

/-! ## Tensor powers -/

open OAI.NumberTheory.Transcendence.TPower hiding slot

section
variable {J A : Type} [CommMonoid A]

/-- Monomials (words) of length m in x, as a pure tensor. -/
def monos (m : ℕ) (x : J → A) : (Fin m → J) → A :=
  piKVec (fun _ => x)

lemma monos_apply (m : ℕ) (x : J → A) (w : Fin m → J) :
    monos m x w = ∏ l, x (w l) := rfl

lemma monos_vecMul [Fintype J] (m : ℕ) (x : J → R) (B : Matrix J J R) :
    monos m (x ᵥ* B) = monos m x ᵥ* tmat (Fin m) B :=
  (piKronecker_vecMul (fun _ => x) (fun _ => B)).symm

lemma monos_smul (m : ℕ) (c : R) (x : J → R) :
    monos m (c • x) = c ^ m • monos m x := by
  simpa only [monos, Fintype.card_fin] using piKVec_smul_const c (fun _ : Fin m => x)

end

abbrev Word (n : ι → ℕ) (m : ℕ) := Fin m → Tup n

variable {m : ℕ}

def counts (w : Word n m) (a : Cell n) : ℕ :=
  ∑ l, count (w l) a

omit [Fintype ι] in
lemma counts_sum (w : Word n m) (i : ι) : ∑ j, counts w ⟨i, j⟩ = m := by
  unfold counts
  rw [Finset.sum_comm]
  simp [count]

omit [Fintype ι] in
lemma counts_cast (w : Word n m) :
    (fun a => (counts w a : ℚ)) = ∑ l, mark (w l) := by
  funext a
  rw [counts, Nat.cast_sum, Finset.sum_apply]
  rfl

lemma monos_wtProd {A : Type} [CommMonoid A] (d : Cell n → A) (w : Word n m) :
    monos m (wtProd d) w = ∏ a, d a ^ counts w a := by
  simp only [monos_apply, wtProd_count, counts]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

lemma tmat_kron_diagG (d : Cell n → Rˣ) (m : ℕ) :
    tmat (Fin m) (kron (diagG d)) = diagonal (fun w => ∏ a, (d a).val ^ counts w a) := by
  rw [kron_diagG, tmat_diagonal]
  exact congrArg diagonal (funext (monos_wtProd _))

lemma monos_act [DecidableEq ι] (m : ℕ) (x : Tup n → R) (g : GLs n R) :
    monos m (act x g) = monos m x ᵥ* tmat (Fin m) (kron g) :=
  monos_vecMul ..

/-! ## Passing to associated graded -/

section

variable {v : Weight n} {g g' : GLs n R}

lemma kron_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {j k : Tup n} (hle : wt v k ≤ wt v j) :
    kron g j k = kron g' j k := by
  by_cases h : ∀ i, v ⟨i, j i⟩ ≤ v ⟨i, k i⟩
  · have eqs := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => h i) hle)
    exact Finset.prod_congr rfl fun i hi => he i _ _ (eqs i hi)
  · have aux {g} (hg : g ∈ Par R v) : kron g j k = 0 :=
      by_contra fun hn => h (kron_Par_ne hg hn)
    rw [aux hg, aux hg']

variable [DecidableEq ι] {x : Tup n → R}

lemma act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {k : Tup n} (hle : ∀ j, x j ≠ 0 → wt v k ≤ wt v j) :
    act x g k = act x g' k := by
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j = 0
  · simp [h]
  rw [kron_congr_blocks hg hg' he (hle j h)]

lemma monos_act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    (hle : ∀ j, x j ≠ 0 → v ⬝ᵥ v ≤ wt v j)
    {w : Word n m} (hw : ∀ a, (counts w a : ℚ) = m * v a) :
    monos m (act x g) w = monos m (act x g') w := by
  by_cases h : ∀ l, v ⬝ᵥ v ≤ wt v (w l)
  · have hc : ∑ l, mark (w l) = (m : ℚ) • v :=
      (counts_cast w).symm.trans (funext hw)
    have eq : ∑ _l : Fin m, v ⬝ᵥ v = ∑ l, wt v (w l) := by
      simp [← dotProduct_mark, ← dotProduct_sum, hc, dotProduct_smul]
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp eq
    exact Finset.prod_congr rfl fun l hl => act_congr_blocks hg hg' he fun j hj =>
      (eqs l hl).ge.trans (hle j hj)
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have aux {g} (hg : g ∈ Par R v) : monos m (act x g) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by_contra fun hn =>
        hl (lower_act_Par hg hle (w l) hn))
    rw [aux hg, aux hg']

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

end

/-!
# Rational nearest point on a state polytope

A nonempty finite family of rational vectors has a rational convex combination
closest to zero. We first use the ordinary Euclidean projection theorem and
then transfer complementary slackness to ℚ. This gives a weight optimization
lemma for tensors in fixed coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module Filter Topology
open scoped RealInnerProductSpace

public theorem positive_retraction {I : Type} [Finite I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (x i) := by
  let b := Free.chooseBasis ℚ ℝ
  choose s hs using fun j =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b j)
  let f (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ fun j => s j n
  have lim (y : ℝ) : Tendsto (fun n => (f n y : ℝ)) atTop (𝓝 y) := by
    nth_rw 2 [← b.linearCombination_repr y]
    simp only [f, Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum,
      smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hs j).2.2
  have pos (y : ℝ) (hy : 0 < y) : ∀ᶠ n in atTop, 0 < f n y := by
    simpa using (lim y).eventually (lt_mem_nhds hy)
  have nn : ∀ᶠ n in atTop, ∀ i, 0 ≤ f n (x i) := by
    rw [eventually_all]
    intro i
    rcases (hx i).eq_or_lt with h|h
    · simp [← h]
    exact (pos _ h).mono fun _ h' => h'.le
  obtain ⟨n, hn, h⟩ := ((pos 1 one_pos).and nn).exists
  exact ⟨(f n 1)⁻¹ • f n, inv_mul_cancel₀ hn.ne', fun i =>
    mul_nonneg (inv_nonneg.mpr hn.le) (h i)⟩

section

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

lemma nearest_real (v : I → J → ℝ) :
    ∃ y : J → ℝ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  classical
  let u (i : I) : EuclideanSpace ℝ J := WithLp.toLp 2 (v i)
  have sub := subset_convexHull ℝ (Set.range u)
  have conv := convex_convexHull ℝ (Set.range u)
  obtain ⟨x, hx, h⟩ := exists_norm_eq_iInf_of_complete_convex
    ((Set.range_nonempty u).mono sub)
    ((Set.finite_range u).isCompact_convexHull ℝ).isComplete conv 0
  refine ⟨x.ofLp, fun i => ?_, ?_⟩
  · have hi := (norm_eq_iInf_iff_real_inner_le_zero conv hx).mp h (u i) (sub ⟨i, rfl⟩)
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg,
      ← real_inner_comm x (u i)] at hi
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    exact hi
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, nn, total, e⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at e
  refine ⟨fun i => if i ∈ s then w i else 0,
    fun i => by by_cases hi : i ∈ s <;> simp [hi, nn], ?_, ?_⟩
  · simp [total]
  · rw [← e]
    simp [ite_smul, u]

/-- Nearest point in a rational convex hull. -/
public theorem nearest_rat (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  obtain ⟨y, hy, w, hw0, hw1, rfl⟩ := nearest_real fun i j => (v i j : ℝ)
  set y := ∑ k, w k • fun j => (v k j : ℝ)
  let s (i : I) := y ⬝ᵥ (fun j => (v i j : ℝ)) - y ⬝ᵥ y
  have hs (i : I) : 0 ≤ s i := sub_nonneg.mpr (hy i)
  -- Complementary slackness: for each i with nonzero weight, the bound is tight.
  have hcs : ∀ i ∈ Finset.univ, w i * s i = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw0 i) (hs i)).mp ?_
    simp only [s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, sub_eq_zero]
    simp only [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sum, y]
  obtain ⟨f, hf1, hf⟩ := positive_retraction (Sum.elim w s) (Sum.rec hw0 hs)
  have hf' (x : ℝ) (q : ℚ) : f (x * q) = f x * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hv (k : I) : (∑ i, f (w i) • v i) ⬝ᵥ v k = f (s k) + f (y ⬝ᵥ y) := by
    rw [← map_add, sub_add_cancel]
    simp only [y, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      map_sum, mul_assoc, ← Rat.cast_mul, hf']
  have hyy : (∑ i, f (w i) • v i) ⬝ᵥ (∑ i, f (w i) • v i) = f (y ⬝ᵥ y) := by
    simp only [dotProduct_sum, dotProduct_smul, hv, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← map_sum, hw1, hf1, one_mul]
    rw [Finset.sum_eq_zero fun x hx => ?_, zero_add]
    rcases mul_eq_zero.mp (hcs x hx) with h | h <;> simp [h]
  refine ⟨_, fun i => ?_, fun i => f (w i), fun i => hf (.inl i), by rw [← map_sum, hw1, hf1], rfl⟩
  simpa [hyy, hv] using hf (.inr i)

end

@[expose] public section

-- Cf. Transcendence.rat_vec_multiple; here avoid unrelated imports.
lemma integer_multiple {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℤ, ∀ i, (c i : ℚ) = m * x i := by
  classical
  let d i := (x i).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun _ _ => Rat.den_pos _),
    (fun i => ((Finset.univ.erase i).prod d : ℕ) * (x i).num), fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num,
    ← Finset.prod_erase_mul _ d (Finset.mem_univ i), Nat.cast_mul, mul_assoc]

lemma natural_multiple {I : Type} [Fintype I] {x : I → ℚ} (hx : ∀ i, 0 ≤ x i) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℕ, ∀ i, (c i : ℚ) = m * x i := by
  obtain ⟨m, hm, c, e⟩ := integer_multiple x
  refine ⟨m, hm, fun i => (c i).toNat, fun i => ?_⟩
  have nn : 0 ≤ (c i : ℚ) := (e i).symm ▸ mul_nonneg (by positivity) (hx i)
  rw [← e i]
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ c i by exact_mod_cast nn)

lemma nearest_uniform {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ a : Fin m → I, ∑ l, v (a l) = (m : ℚ) • y := by
  obtain ⟨y, hy, w, nn, total, e⟩ := nearest_rat v
  obtain ⟨m, hm, c, hc⟩ := natural_multiple nn
  have h : ∑ i, (c i : ℚ) = m := by simp [hc, ← Finset.mul_sum, total]
  have hm' : ∑ i, c i = m := by exact_mod_cast h
  let f : (Σ i, Fin (c i)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm'])
  refine ⟨y, hy, m, hm, fun l => (f.symm l).fst, ?_⟩
  rw [← f.sum_comp, Fintype.sum_sigma, ← e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← hc i, Nat.cast_smul_eq_nsmul]
  simp

/-! ## Scaling weights -/

variable {ι : Type} {n : ι → ℕ}

/-- Integer multiplicities realizing a rational weight. -/
structure Scale (w : Weight n) (m : ℕ) (c : Cell n → ℕ) : Prop where
  pos : 0 < m
  cast : ∀ a, (c a : ℚ) = m * w a

namespace Scale

variable {w : Weight n} {m : ℕ} {c : Cell n → ℕ} (h : Scale w m c)
include h

lemma le_iff {a b} : c a ≤ c b ↔ w a ≤ w b := by
  rw [← Nat.cast_le (α := ℚ), h.cast, h.cast,
    mul_le_mul_iff_right₀ (by exact_mod_cast h.pos)]

lemma eq_iff {a b} : c a = c b ↔ w a = w b := by
  rw [le_antisymm_iff, h.le_iff, h.le_iff, ← le_antisymm_iff]

lemma increasing (hw : Increasing w) : Increasing c :=
  fun i _ _ h' => h.le_iff.mpr (hw i h')

lemma mul_swap {m' : ℕ} {c' : Cell n → ℕ} (h' : Scale w m' c') (a : Cell n) :
    m' * c a = m * c' a := by
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, Nat.cast_mul, h.cast, h'.cast,
    mul_left_comm]

lemma levi_to_weight {R : Type} [CommRing R] {g : GLs n R}
    (hg : g ∈ Levi R c) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ ne => mem_levi.mp (hg i) (h.eq_iff.not.mpr ne)

end Scale

/-! ## Best weight in fixed coordinates -/

/-- Rational convex hull membership, with integer multiplicities. -/
def Centered (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∃ m, ∃ a : Word n m, (∀ l, a l ∈ s) ∧ Scale w m (counts a)

variable [Fintype ι]

/-- Objective function (squared norm). -/
def score (w : Weight n) : ℚ := w ⬝ᵥ w

lemma score_perm (w : Weight n) (p : Perms n) :
    score (w ∘ permCell p) = score w :=
  Equiv.sum_comp (permCell p) fun a => w a * w a

/-- The hyperplane normal to `w` through `w` separates the origin
from the marks of `s`. -/
def Feasible (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∀ j ∈ s, score w ≤ wt w j

variable {s : Set (Tup n)} {v w : Weight n}

lemma best_weight (hs : s.Nonempty) : ∃ w, Feasible s w ∧ Centered s w := by
  classical
  have : Nonempty s := hs.to_subtype
  obtain ⟨w, hw, m, hm, a, ha⟩ := nearest_uniform fun j : s => mark j.val
  let b : Word n m := fun l => a l
  exact ⟨w, fun j hj => (hw ⟨j, hj⟩).trans_eq (dotProduct_mark w j),
    m, b, fun l => (a l).prop, hm, congrFun ((counts_cast b).trans ha)⟩

lemma Feasible.le_dotProduct (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ v ⬝ᵥ w := by
  obtain ⟨m, a, ha, h⟩ := hw
  have he : ∑ l, mark (a l) = (m : ℚ) • w :=
    (counts_cast a).symm.trans (funext h.cast)
  have := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hv (a l) (ha l))
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℚ) by exact_mod_cast h.pos)
  simpa [← dotProduct_mark, ← dotProduct_sum, he, dotProduct_smul] using this

lemma Feasible.eq_centered (hv : Feasible s v) (hw : Centered s w)
    (h : score w ≤ score v) : v = w := by
  have h' := hv.le_dotProduct hw
  unfold score at h h'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v]
  linarith

lemma Feasible.le_centered (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ score w := by
  by_contra! hn
  exact hn.ne' (congrArg score (hv.eq_centered hw hn.le))

lemma Feasible.centered (hw : Feasible s w) (hs : s.Nonempty)
    (h : ∀ v, Feasible s v → score v ≤ score w) : Centered s w := by
  obtain ⟨v, hv, hc⟩ := best_weight hs
  exact (hw.eq_centered hc (h v hv)).symm ▸ hc

lemma exists_max_feasible (S : Set (Set (Tup n))) (hS : S.Nonempty)
    (hne : ∀ s ∈ S, Set.Nonempty s) :
    ∃ s ∈ S, ∃ w, Feasible s w ∧
      ∀ t ∈ S, ∀ v, Feasible t v → score v ≤ score w := by
  have : Nonempty S := hS.to_subtype
  choose b f c using fun s : S => best_weight (hne s.val s.prop)
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s => score (b s))
  exact ⟨s, s.prop, b s, f s, fun t ht _ h => (h.le_centered (c ⟨t, ht⟩)).trans (hs _)⟩

/-! ## Tensors -/

variable {R S : Type} [CommRing R] [CommRing S] {x : Tup n → R}

open Function (support)

lemma Feasible.comp (h : Feasible (support x) w) (f : R →+* S) :
    Feasible (support (f ∘ x)) w :=
  fun j hj => h j (fun h0 => hj ((congrArg f h0).trans (map_zero f)))

lemma Feasible.of_comp (f : R →+* S) (hf : Function.Injective f)
    (h : Feasible (support (f ∘ x)) w) : Feasible (support x) w :=
  fun j hj => h j (fun h0 => hj (hf (h0.trans (map_zero f).symm)))

variable [DecidableEq ι]

lemma Feasible.act_Par (h : Feasible (support x) w)
    {g : GLs n R} (hg : g ∈ Par R w) :
    Feasible (support (act x g)) w :=
  lower_act_Par hg h

lemma Feasible.permute (h : Feasible (support x) w) (p : Perms n) :
    Feasible (support (act x (permG R p))) (w ∘ permCell p) := by
  intro j hj
  rw [score_perm, wt_perm]
  apply h
  change x _ ≠ 0
  rwa [← act_permG x]

end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
