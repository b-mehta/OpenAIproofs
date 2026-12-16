module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs

/-!
# Regular maps

This file develops the basic API for regular maps (morphisms of preaffine
spaces, in particular of affine varieties), including how they interact
with products, subsets, units and basic matrix operations.

Often `fun_prop` can dispatch regularity goals directly. In situations where
it struggles, notably around matrices or units, the lemmas
`regular_matrix`, `Regular.matrix_apply`, `regular_units_iff` and
`Regular.units_val` may be useful.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]

/-! ## Basics -/

theorem regular_id : Regular (id : X → X) :=
  fun _ hg => hg

@[fun_prop] theorem regular_id' : Regular (fun x : X => x) := regular_id

@[fun_prop] theorem regular_const {y : Y} : Regular (fun _ : X => y) :=
  fun g _ => (coords X).algebraMap_mem (g y)

theorem Regular.comp {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular (g ∘ f) :=
  fun _ hp => hf (hg hp)

@[fun_prop] theorem Regular.comp' {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular fun x => g (f x) :=
  hg.comp hf

theorem Regular.congr {f g : X → Y} (hf : Regular f) (h : ∀ x, f x = g x) :
    Regular g :=
  funext h ▸ hf

@[simp] theorem point_apply (x : X) (f : coords X) : point x f = f.val x := rfl

theorem regular_iff_le_comap {f : X → Y} :
    Regular f ↔ coords Y ≤ (coords X).comap (functionPull f) :=
  .rfl

theorem regular_iff_map_le {f : X → Y} :
    Regular f ↔ (coords Y).map (functionPull f) ≤ coords X :=
  regular_iff_le_comap.trans Subalgebra.map_le.symm

/-- Regular functions into the line are exactly coordinates. -/
theorem regular_iff {f : X → ℂ} : Regular f ↔ f ∈ coords X := by
  constructor
  · intro hf
    have h : (id : ℂ → ℂ) ∈ coords ℂ :=
      Algebra.subset_adjoin (mem_singleton _)
    exact hf h
  · intro hf
    apply regular_iff_le_comap.mpr
    apply Algebra.adjoin_le
    rintro _ rfl
    exact hf

theorem Regular.mem_coords {f : X → ℂ} (hf : Regular f) : f ∈ coords X :=
  regular_iff.mp hf

theorem regular_coord (f : coords X) : Regular f.val :=
  regular_iff.mpr f.property

/-- Bundle a regular scalar function as a coordinate. -/
def Regular.coord {f : X → ℂ} (hf : Regular f) : coords X := ⟨f, hf.mem_coords⟩

@[simp] theorem Regular.coord_val {f : X → ℂ} (hf : Regular f) : hf.coord.val = f := rfl

/-! ## Products -/

@[fun_prop] theorem regular_fst : Regular (Prod.fst : X × Y → X) :=
  regular_iff_map_le.mpr le_sup_left

@[fun_prop] theorem regular_snd : Regular (Prod.snd : X × Y → Y) :=
  regular_iff_map_le.mpr le_sup_right

theorem Regular.fst {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).1 := regular_fst.comp hf

theorem Regular.snd {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).2 := regular_snd.comp hf

@[fun_prop] theorem Regular.prodMk {f : X → Y} {g : X → Z}
    (hf : Regular f) (hg : Regular g) : Regular fun x => (f x, g x) :=
  regular_iff_le_comap.mpr <| sup_le
    (Subalgebra.map_le.mpr fun _ h => hf h)
    (Subalgebra.map_le.mpr fun _ h => hg h)

theorem regular_prod_iff {f : X → Y × Z} :
    Regular f ↔ Regular (fun x => (f x).1) ∧ Regular (fun x => (f x).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

section Pi

variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]

@[fun_prop] theorem regular_apply (i : ι) : Regular fun x : ∀ i, A i => x i :=
  regular_iff_map_le.mpr (le_iSup (fun i => (coords (A i)).map
    (functionPull (fun x : ∀ i, A i => x i))) i)

theorem Regular.apply {f : X → (∀ i, A i)} (hf : Regular f) (i : ι) :
    Regular fun x => f x i :=
  (regular_apply i).comp hf

@[fun_prop] theorem regular_pi {f : X → (∀ i, A i)} (h : ∀ i, Regular (fun x => f x i)) :
    Regular f :=
  regular_iff_le_comap.mpr <| iSup_le fun i => Subalgebra.map_le.mpr fun _ hg => h i hg

theorem regular_pi_iff {f : X → (∀ i, A i)} :
    Regular f ↔ ∀ i, Regular (fun x => f x i) :=
  ⟨fun h => h.apply, regular_pi⟩

end Pi

/-! ## Induced structures and subtypes -/

/-- `f` induces the preaffine structure on its source. -/
def ZInducing (f : X → Y) : Prop :=
  coords X = (coords Y).map (functionPull f)

theorem ZInducing.regular {f : X → Y} (hf : ZInducing f) : Regular f :=
  regular_iff_map_le.mpr (le_of_eq hf.symm)

theorem ZInducing.exists_extend {f : X → Y} (hf : ZInducing f)
    {g : X → ℂ} (hg : Regular g) : ∃ h : Y → ℂ, Regular h ∧ h ∘ f = g := by
  have h : g ∈ (coords Y).map (functionPull f) := hf ▸ hg.mem_coords
  obtain ⟨h, hreg, heq⟩ := Subalgebra.mem_map.mp h
  exact ⟨h, regular_iff.mpr hreg, heq⟩

theorem ZInducing.surjective_pull {f : X → Y} (hf : ZInducing f) :
    Function.Surjective hf.regular.pull := by
  intro g
  obtain ⟨h, hreg, heq⟩ := hf.exists_extend (regular_coord g)
  exact ⟨hreg.coord, Subtype.ext heq⟩

theorem Regular.zInducing_iff {f : X → Y} (hf : Regular f) :
    ZInducing f ↔ Function.Surjective hf.pull := by
  refine ⟨fun h => h.surjective_pull, fun h => le_antisymm ?_ (regular_iff_map_le.mp hf)⟩
  intro g hg
  obtain ⟨p, hp⟩ := h ⟨g, hg⟩
  exact Subalgebra.mem_map.mpr ⟨p.val, p.property, congrArg Subtype.val hp⟩

theorem ZInducing.regular_iff {g : Y → Z} (hg : ZInducing g) {f : X → Y} :
    Regular f ↔ Regular (g ∘ f) := by
  refine ⟨fun h => hg.regular.comp h, fun h p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hg.exists_extend (Groups.regular_iff.mpr hp)
  exact h hq.mem_coords

theorem ZInducing.comp {f : X → Y} {g : Y → Z}
    (hg : ZInducing g) (hf : ZInducing f) : ZInducing (g ∘ f) := by
  refine (hg.regular.comp hf.regular).zInducing_iff.mpr ?_
  exact hf.surjective_pull.comp hg.surjective_pull

theorem zInducing_id : ZInducing (id : X → X) :=
  regular_id.zInducing_iff.mpr (fun x => ⟨x, rfl⟩)

theorem zInducing_subtype_val {p : X → Prop} : ZInducing (@Subtype.val X p) := rfl

@[fun_prop] theorem regular_subtype_val {p : X → Prop} : Regular (@Subtype.val X p) :=
  zInducing_subtype_val.regular

@[fun_prop] theorem Regular.subtype_mk {p : Y → Prop} {f : X → Y}
    (hf : Regular f) (h : ∀ x, p (f x)) :
    Regular fun x => (⟨f x, h x⟩ : Subtype p) :=
  zInducing_subtype_val.regular_iff.mpr hf

theorem Regular.subtype_val {p : Y → Prop} {f : X → Subtype p}
    (hf : Regular f) : Regular (fun x => (f x).val) :=
  regular_subtype_val.comp hf

theorem regular_subtype_iff {p : Y → Prop} {f : X → Subtype p} :
    Regular f ↔ Regular (fun x => (f x).val) :=
  zInducing_subtype_val.regular_iff

@[fun_prop] theorem Regular.restrict {f : X → Y} (hf : Regular f) (s : Set X) :
    Regular (s.domRestrict f) :=
  hf.comp regular_subtype_val

@[fun_prop] theorem Regular.codRestrict {f : X → Y} (hf : Regular f) {s : Set Y}
    (h : ∀ x, f x ∈ s) : Regular (s.codRestrict f h) :=
  hf.subtype_mk h

/-! ## Units -/

section Units

variable [Monoid Y]

theorem zInducing_units : ZInducing (fun x : Yˣ => ((x : Y), (↑(x⁻¹) : Y))) := rfl

theorem regular_units_iff {f : X → Yˣ} :
    Regular f ↔ Regular (fun x => (f x : Y)) ∧ Regular (fun x => (↑((f x)⁻¹) : Y)) :=
  zInducing_units.regular_iff.trans regular_prod_iff

@[fun_prop] theorem regular_units_val : Regular (fun x : Yˣ => (x : Y)) :=
  zInducing_units.regular.fst

@[fun_prop] theorem regular_units_inv : Regular (@Units.inv Y _) :=
  zInducing_units.regular.snd

theorem Regular.units_val {f : X → Yˣ} (hf : Regular f) : Regular (fun x => (f x : Y)) :=
  regular_units_val.comp hf

end Units

/-! ## Operations -/

/-- Regularity of addition as an operation. -/
class RegularAdd (X : Type) [Preaffine X] [Add X] : Prop where
  regular_add : Regular (fun p : X × X => p.1 + p.2)

/-- Regularity of negation as an operation. -/
class RegularNeg (X : Type) [Preaffine X] [Neg X] : Prop where
  regular_neg : Regular (fun x : X => -x)

/-- Regularity of multiplication as an operation. -/
@[to_additive existing]
class RegularMul (X : Type) [Preaffine X] [Mul X] : Prop where
  regular_mul : Regular (fun p : X × X => p.1 * p.2)

/-- Regularity of inversion as an operation. -/
@[to_additive existing]
class RegularInv (X : Type) [Preaffine X] [Inv X] : Prop where
  regular_inv : Regular (fun x : X => x⁻¹)

/-- Regularity of scalar multiplication as an operation. -/
class RegularSMul (X Y : Type) [Preaffine X] [Preaffine Y] [SMul X Y] : Prop where
  regular_smul : Regular (fun p : X × Y => p.1 • p.2)

export RegularMul (regular_mul)
export RegularAdd (regular_add)
export RegularInv (regular_inv)
export RegularNeg (regular_neg)
export RegularSMul (regular_smul)

@[to_additive (attr := fun_prop)] theorem Regular.mul [Mul Y] [RegularMul Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x * g x :=
  regular_mul.comp (hf.prodMk hg)

@[to_additive (attr := fun_prop)] theorem Regular.inv [Inv Y] [RegularInv Y]
    {f : X → Y} (hf : Regular f) :
    Regular fun x => (f x)⁻¹ :=
  regular_inv.comp hf

@[to_additive (attr := fun_prop)] theorem Regular.div [DivInvMonoid Y]
    [RegularMul Y] [RegularInv Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x / g x :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem Regular.smul [SMul Y Z] [RegularSMul Y Z]
    {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x • g x :=
  regular_smul.comp (hf.prodMk hg)

@[to_additive (attr := fun_prop)] theorem Regular.pow [Monoid Y] [RegularMul Y]
    {f : X → Y} (hf : Regular f) (n : ℕ) :
    Regular fun x => (f x)^n := by
  induction n with
  | zero => simpa only [pow_zero] using (regular_const (X := X) (y := (1 : Y)))
  | succ _ ih => simpa only [pow_succ] using ih.mul hf

@[to_additive (attr := fun_prop)] theorem regular_finsetProd
    [CommMonoid Y] [RegularMul Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Regular (f i)) :
    Regular fun x => ∏ i ∈ s, f i x := by
  have h := Finset.prod_induction f Regular (fun _ _ => Regular.mul) regular_const hf
  exact h.congr fun _ => Finset.prod_apply _ _ _

instance : RegularMul ℂ where
  regular_mul := regular_iff.mpr <| (coords (ℂ × ℂ)).mul_mem
    regular_fst.mem_coords regular_snd.mem_coords

instance : RegularSMul ℂ ℂ where
  regular_smul := regular_mul

instance : RegularAdd ℂ where
  regular_add := regular_iff.mpr <| (coords (ℂ × ℂ)).add_mem
    regular_fst.mem_coords regular_snd.mem_coords

instance : RegularNeg ℂ where
  regular_neg := regular_iff.mpr <| (coords ℂ).neg_mem regular_id.mem_coords

@[to_additive]
instance [Mul X] [Mul Y] [RegularMul X] [RegularMul Y] : RegularMul (X × Y) where
  regular_mul := (regular_fst.fst.mul regular_snd.fst).prodMk
    (regular_fst.snd.mul regular_snd.snd)

@[to_additive]
instance [Inv X] [Inv Y] [RegularInv X] [RegularInv Y] : RegularInv (X × Y) where
  regular_inv := regular_fst.inv.prodMk regular_snd.inv

instance [Monoid X] : RegularInv Xˣ where
  regular_inv := regular_units_iff.mpr
    ⟨regular_units_inv, by simpa only [inv_inv] using (regular_units_val (Y := X))⟩

instance [Monoid X] [RegularMul X] : RegularMul Xˣ where
  regular_mul := regular_units_iff.mpr
    ⟨regular_fst.units_val.mul regular_snd.units_val,
      by simp only [_root_.mul_inv_rev, Units.val_mul]; fun_prop⟩

/-! ## More operations -/

/-! ## Matrices -/

variable {l m n o : Type}

/-- Entrywise test for regularity into matrix space. -/
theorem regular_matrix_iff {A : X → Matrix m n Y} :
    Regular A ↔ ∀ i j, Regular fun x => A x i j :=
  show Regular (fun x i j => A x i j) ↔ _ by simp only [regular_pi_iff]

theorem regular_matrix {A : X → Matrix m n Y}
    (h : ∀ i j, Regular fun x => A x i j) : Regular A :=
  regular_matrix_iff.mpr h

theorem Regular.matrix_apply {A : X → Matrix m n Y} (h : Regular A)
    (i : m) (j : n) : Regular fun x => A x i j :=
  regular_matrix_iff.mp h i j

@[fun_prop] theorem Regular.matrix_of {A : X → m → n → Y} (h : Regular A) :
    Regular fun x => Matrix.of (A x) :=
  h

@[fun_prop] theorem Regular.matrix_mul [Fintype n] [Mul Y] [AddCommMonoid Y]
    [RegularMul Y] [RegularAdd Y] {A : X → Matrix m n Y} {B : X → Matrix n o Y}
    (hA : Regular A) (hB : Regular B) :
    Regular fun x => A x * B x := by
  apply regular_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact regular_finsetSum _ fun k _ => (hA.matrix_apply i k).mul (hB.matrix_apply k j)

instance [Fintype n] [Mul X] [AddCommMonoid X] [RegularMul X] [RegularAdd X] :
    RegularMul (Matrix n n X) where
  regular_mul := regular_fst.matrix_mul regular_snd

/-! ## Evaluation `fun_prop` rules for function-valued coercions -/

@[fun_prop] theorem Regular.gl_row [Fintype n] [DecidableEq n] [Semiring Y]
    {A : X → GL n Y} (h : Regular A) (i : n) :
    Regular fun x => A x i :=
  regular_pi fun j => h.units_val.matrix_apply i j

/-! ## Polynomials -/

section

variable [CommSemiring Y] [RegularAdd Y] [RegularMul Y]
    {R : Type*} [CommSemiring R] [Algebra R Y]

@[fun_prop] theorem Regular.aeval {f : X → Y} (hf : Regular f) (p : Polynomial R) :
    Regular fun x => Polynomial.aeval (f x) p := by
  induction p using Polynomial.induction_on with
  | C r => simpa only [Polynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | monomial n r _ =>
    simpa only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] using
      (regular_const (y := algebraMap R Y r)).mul (hf.pow (n+1))

@[fun_prop] theorem Regular.mv_aeval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n R) : Regular fun x => MvPolynomial.aeval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hf.apply i)

@[fun_prop] theorem Regular.mv_eval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n Y) : Regular fun x => MvPolynomial.eval (f x) p :=
  hf.mv_aeval p

@[fun_prop] theorem Regular.poly_eval {f : X → Y} (hf : Regular f)
    (p : Polynomial Y) : Regular fun x => Polynomial.eval (f x) p :=
  hf.aeval p

end

end OAI.NumberTheory.Transcendence.Groups
