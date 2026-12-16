module

public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! # Local-point tests

* In SFT over a locally Noetherian scheme, points valued in local rings
  fully faithfully embed into presheaves, if tested naturally against all
  maps (not just local homomorphisms). See `SFT.Hom.ofLocalPt`.

  Idea: spread the operation on a single stalk point to a neighborhood.
  After shrinking so the stalk is schematically dense in the neighborhood,
  agrees on all local points there by separatedness.

* Isomorphisms among qc or lfp maps, and certain other properties, can be tested on local points.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X Y Z S : Scheme.{u}}

/-! ## Separated target and dense maps -/


lemma IsSchemeTheoreticallyDominant.of_precomp (p : X ⟶ Y) (q : Y ⟶ Z)
    (h : IsSchemeTheoreticallyDominant (p ≫ q)) : IsSchemeTheoreticallyDominant q :=
  ⟨bot_unique ((p.le_ker_comp q).trans_eq h.ker_eq_bot)⟩

lemma ext_of_dense {f g : X ⟶ Y} (s : Y ⟶ S) [IsSeparated s] (w : f ≫ s = g ≫ s)
    (p : Z ⟶ X) [IsSchemeTheoreticallyDominant p] (e : p ≫ f = p ≫ g) : f = g := by
  let i := pullback.lift f g w
  let d := pullback.diagonal s
  have w' : p ≫ i = (p ≫ f) ≫ d := by
    apply pullback.hom_ext <;> simp [i, d, pullback.lift_fst, pullback.lift_snd, e]
  have := IsSchemeTheoreticallyDominant.of_precomp (pullback.lift _ _ w') (pullback.fst i d)
    (by rw [pullback.lift_fst]; infer_instance)
  have := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (pullback.fst i d).ker_eq_bot
  rw [← cancel_epi (pullback.fst i d)]
  have e₁ := pullback.condition_assoc (f := i) (g := d) (pullback.fst s s)
  have e₂ := pullback.condition_assoc (f := i) (g := d) (pullback.snd s s)
  simp only [i, d, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
    pullback.diagonal_snd] at e₁ e₂
  exact e₁.trans e₂.symm


lemma dense_specMap {A B : CommRingCat.{u}} (f : A ⟶ B) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map f) := by
  have h : Function.Injective (Spec.map f).appTop := by
    intro x y e
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).injective
    apply hf
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality,
      CommRingCat.comp_apply, CommRingCat.comp_apply, e]
  constructor
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp h

end AlgebraicGeometry
