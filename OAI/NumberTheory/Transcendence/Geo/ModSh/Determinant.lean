module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basis
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Compactness.Compact
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange

/-!
# Determinants of short exact sequences

For a short exact sequence of sheaf modules whose first and last terms
have stalkwise bases of sizes `a`, `c` respectively, we give the determinant
isomorphism `ModSh.detExact`. Use compatible bases and determinants of
block triangular matrices to construct and characterize it on stalks,
then deduce it is a sheaf morphism by that characterization.

Also the determinant isomorphism for a sum of lines (in the context of
`LineBundle`), and as a corollary the computation of the isomorphism class
for a module resolved by two sums of lines, or of line bundle powers:
`ModSh.det_quotient_lines`, `ModSh.det_quotient_powers`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped TensorProduct
open Module

namespace Wedge

variable {R : Type*} [CommRing R]
  {A : Type*} [AddCommGroup A] [Module R A]
  {B : Type*} [AddCommGroup B] [Module R B]
  {C : Type*} [AddCommGroup C] [Module R C]
  {a b c : ℕ}
  (i : A →ₗ[R] B) (p : B →ₗ[R] C)

/-- In a short exact sequence of finite free modules, there is a basis of
the middle module compatible (at least through determinant) with the bases
at either end. -/
lemma exists_det_basis (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (α : Basis (Fin a) R A) (γ : Basis (Fin c) R C) :
    ∃ β : Basis (Fin (a + c)) R B, ∀ x y,
      β.det (Fin.append (i ∘ x) y) = α.det x * γ.det (p ∘ y) := by
  have := Module.Free.of_basis γ
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨e, hi', hp'⟩ := h.splitSurjectiveEquiv hi ⟨s, hs⟩
  refine ⟨((α.prod γ).map e.symm).reindex finSumFinEquiv, fun x y ↦ ?_⟩
  rw [Basis.det_reindex, Basis.det_map, LinearEquiv.symm_symm, Basis.det_apply,
    Basis.det_apply, Basis.det_apply, ← Matrix.det_fromBlocks_zero₂₁ _
      (α.toMatrix (Prod.fst ∘ e ∘ y))]
  apply congrArg Matrix.det
  ext u v
  cases u <;> cases v <;>
    simp [hi', hp', Basis.toMatrix_apply]

lemma exists_detExact (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (ha : Nonempty (Basis (Fin a) R A)) (hc : Nonempty (Basis (Fin c) R C))
    (hb : a + c = b) :
    ∃ e : Wedge R a A ⊗[R] Wedge R c C ≃ₗ[R] Wedge R b B, ∀ x y,
      e (x ⊗ₜ[R] map c p y) = mul hb (map a i x) y := by
  subst b
  obtain ⟨α⟩ := ha
  obtain ⟨γ⟩ := hc
  obtain ⟨β, hβ⟩ := exists_det_basis i p hi h hp α γ
  refine ⟨TensorProduct.congr (volume α) (volume γ) ≪≫ₗ TensorProduct.lid R R ≪≫ₗ
    (volume β).symm, fun x y ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul, LinearEquiv.symm_apply_eq]
  refine DFunLike.congr_fun (ext_top α
    (f := (LinearMap.mulRight R (volume γ (map c p y))).comp (volume α).toLinearMap)
    (g := (volume β).toLinearMap.comp (((mul rfl).flip y).comp (map a i))) ?_) x
  let x₀ := wedge R a α
  refine DFunLike.congr_fun (ext (f := (LinearMap.mulLeft R (volume α x₀)).comp
    ((volume γ).toLinearMap.comp (map c p)))
    (g := (volume β).toLinearMap.comp (mul rfl (map a i x₀))) ?_) y
  intro v
  simp [x₀, hβ]

end Wedge

namespace ModSh

section

variable {X : Site} {R : RingSh X} {M : ModSh R}
  {A : X.pt → Type*} {a : Sheets A} {g : ∀ p, A p → M p}

lemma Generates.equiv_iff (h : Generates M a g)
    (N : ModSh R) (u : ∀ p, M p ≃ₗ[R p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔ a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  h.map_iff N (fun p ↦ (u p).toLinearMap)

end

section Exact

variable {X : Site} {R : RingSh X}
  {A : ModSh R} {B : ModSh R} {C : ModSh R}
  {a b c : ℕ}
  (i : A.Hom B) (p : B.Hom C)
  (hi : ∀ x, Function.Injective (i x))
  (h : ∀ x, Function.Exact (i x) (p x))
  (hp : ∀ x, Function.Surjective (p x))
  (ha : ∀ x, Nonempty (Basis (Fin a) (R x) (A x)))
  (hc : ∀ x, Nonempty (Basis (Fin c) (R x) (C x)))
  (hb : a + c = b)

include hi h hp ha hc hb

lemma exists_detExact :
    ∃ e : ((A.exterior a).tensor (C.exterior c)).Equiv (B.exterior b), ∀ x s t,
      e x (s ⊗ₜ[R x] Wedge.map c (p x) t) = Wedge.mul hb (Wedge.map a (i x) s) t := by
  choose e he using fun x ↦ Wedge.exists_detExact (i x) (p x)
    (hi x) (h x) (hp x) (ha x) (hc x) hb
  refine ⟨⟨e, ?_⟩, he⟩
  have g : Generates (C.exterior c) (B.exterior c).sheets (fun x ↦ Wedge.map c (p x)) :=
    .of_surjective (p.exterior c).good (fun x ↦ Wedge.map_surjective (hp x))
  apply (((Generates.self (A.exterior a)).tensor g).equiv_iff (B.exterior b) e).mpr
  simp only [he]
  exact fun _ _ hs ↦ (B.wedgeMul hb).good ((i.exterior a).good hs.1) hs.2

/-- Determinant isomorphism associated to a short exact sequence. -/
def detExact : ((A.exterior a).tensor (C.exterior c)).Equiv (B.exterior b) :=
  (exists_detExact i p hi h hp ha hc hb).choose

end Exact

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

/-- Twisting is tensoring with a line bundle. -/
def tensorTwist (M : ModSh R) (L : LineBundle R) :
    (L.toMod.tensor M).Equiv (M.twist L) where
  stalk x := TensorProduct.lid (R x) (M x)
  good := (tensor_map_iff (M := L.toMod) (N := M) (P := M.twist L)
      (fun x ↦ (TensorProduct.lid (R x) (M x)).toLinearMap)).mpr
    (by
      simp only [LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      exact Sheets.map₂_of_regAt fun _ _ _ ↦ LineBundle.RegAt.smul_twist (L := L) (M := M))

end ModSh

end OAI.NumberTheory.Transcendence
