module

public import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Arith.Local.GlobalPlace
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob
public import OAI.NumberTheory.Transcendence.Arith.Relative

/-! # Summary: place and Galois conventions

Corroboration results to help check the finite place conventions in
particular in paper 1. Includes:
* GK/localGal are the actual absolute Galois groups
  of the subfield of ℂ / the completion formed via ι;
* every finite place (prime; normalization compatible with ℚₚ)
  arises; equality = SamePlace; similarly for places (normalized
  valuations) of the algebraic closure; extensions of embeddings,
  change of embeddings;
* inertia, Frobenius (geometric; all lifts);
* residue cardinality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

/-- Claims for each embedding. -/
structure PlaceIdentification (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  norm (x : K) : (finPlace K ι).abv x = ‖ι (inclQbar K x)‖
  residue : resCard K ι = (finPlace K ι).asIdeal.absNorm ∧ resDeg K ι = (finPlace K ι).f
  inertia (σ : GK K) :
    σ ∈ inertiaAt K ι ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x - x)‖ < 1
  frobenius (σ : GK K) :
    IsGeoFrobK K ι σ ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x ^ resCard K ι - x)‖ < 1
  exists_frobenius : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  frobenius_coset (σ : GK K) : IsGeoFrobK K ι σ →
    ∀ τ, IsGeoFrobK K ι τ ↔ σ⁻¹ * τ ∈ inertiaAt K ι

-- In particular `decompAt` above is by definition the range of resK,
-- and inertiaAt is the image of local inertia.

variable (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

private theorem frob_iff (g : GQp p) (q : ℕ) :
    IsGeoFrob g q ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((resQ ι g) x ^ q - x)‖ < 1 := by
  simp only [map_sub, map_pow, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        (((isometry_algHom g.toAlgHom).continuous.pow q).sub continuous_id)

theorem placeIdentification [NumberField K] : PlaceIdentification K ι where
  norm := abv_finPlace K ι
  residue := ⟨resCard_eq_absNorm ..,resDeg_eq_f ..⟩
  inertia σ := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,(mem_inertia_iff_global ι g).mp hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,(mem_inertia_iff_global ι g).mpr h,rfl⟩
  frobenius σ := by
    rw [isGeoFrobK_iff]
    simp_rw [frob_iff ι]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,h,rfl⟩
  exists_frobenius := arithFrobAt_spec ..
  frobenius_coset _ h := h.iff_inv_mul_mem

end OAI.NumberTheory.Transcendence.Arith.Local
