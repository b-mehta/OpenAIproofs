module

public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-! Basic properties of the contact indicator. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

/-- Existence and uniqueness of the extension of a valued point
when the base is affine, provided values from the base lie in
the valuation ring. -/
lemma extends_affine {X' : Scheme.{0}} {A : Type} [CommRing A]
    {E : Type} [Field E] (R : ValuationSubring E)
    (p : X' ⟶ Sp A) [IsProper p] (x : X'.pt E)
    (h : ∀ a, (p.pt x).toRingHom a ∈ R) :
    ∃! y : X'.pt R, y.map R.subtype = x := by
  let φ : A →+* R := (p.pt x).toRingHom.codRestrict R h
  have ww : p.pt x = (Sp.pt φ).map (algebraMap R E) := by
    rw [Sp.pt_map]
    exact (Sp.pt_toRingHom _).symm
  obtain ⟨z, ⟨-, hz⟩, -⟩ := p.existsUnique_val _ _ ww
  have := sep_of_sep p
  exact ⟨z, hz, fun _ h => pt_unique R.subtype Subtype.val_injective (h.trans hz.symm)⟩

/-- Valuation subring at a finite place. -/
abbrev finRing (w : FinPlace F) : ValuationSubring F := (w.valuation F).valuationSubring

lemma mem_finRing (w : FinPlace F) (a : F) :
    a ∈ finRing w ↔ w.abv a ≤ 1 :=
  (w.abv_le_one_iff _).symm

namespace ReductionModel

variable (M : ReductionModel π) (D : Set X) (x : X.pt F)

omit [NumberField F] in
lemma base_j (a : countingBase M.S) :
    (M.model.pt (M.j.pt x)).toRingHom a = (π.pt x).toRingHom a := by
  rw [← Scheme.pt.pt_comp, M.pb.w, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
  rfl

lemma extension {w : FinPlace F} (hw : w.comap (π.pt x).toRingHom ∉ M.S) :
    ∃! y : M.Y.pt (finRing w), y.map (finRing w).subtype = M.j.pt x :=
  extends_affine (finRing w) M.model (M.j.pt x) fun a => by
    rw [mem_finRing, M.base_j, ← FinPlace.abv_comap, FinPlace.abv_le_one_iff]
    exact a.property _ hw

end ReductionModel

lemma countingBase_finiteType (S : Finset (FinPlace K)) :
    Algebra.FiniteType ℤ (countingBase S) := by
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  choose f hf using h
  have fnz (v : FinPlace K) : (f v : K) ≠ 0 := by
    rw [Ne, ← v.abv.eq_zero, v.abv_of_span_eq_pow (hf v)]
    exact inv_ne_zero (pow_ne_zero n v.step_pos.ne')
  let a : K := ∏ v ∈ S, (f v : K)
  have anz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => fnz v)
  have alt (v : FinPlace K) (hv : v ∈ S) : v.abv a < 1 := by
    rw [map_prod, Finset.prod_eq_single_of_mem v hv fun w _ h =>
      FinPlace.abv_of_span_eq_pow_ne (hf w) h.symm, v.abv_of_span_eq_pow (hf v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step hn.ne')
  have aeq (v : FinPlace K) (hv : v ∉ S) : v.abv a = 1 := by
    simpa [a, map_prod] using Finset.prod_eq_one fun w hw =>
      FinPlace.abv_of_span_eq_pow_ne (hf w) (ne_of_mem_of_not_mem hw hv).symm
  refine Algebra.FiniteType.trans (S := 𝓞 K) inferInstance ?_
  rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
  refine ⟨{a⁻¹}, Set.finite_singleton _, le_antisymm ?_ fun x hx => ?_⟩
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    intro v hv
    rw [← FinPlace.abv_le_one_iff, map_inv₀, aeq v hv, inv_one]
  have sx : ∀ᶠ i : ℕ in atTop, ∀ v ∈ S, v.abv (x * a ^ i) ≤ 1 :=
    (eventually_all_finset S).mpr fun v hv => by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) (alt v hv)).const_mul
        (v.abv x)).eventually (ge_mem_nhds (by simp))
  obtain ⟨i, hi⟩ := sx.exists
  have : _root_.IsIntegral ℤ (x * a^i) := (FinPlace.isIntegral_iff _).mpr fun v => by
    by_cases hv : v ∈ S
    · exact hi v hv
    simpa [aeq v hv, FinPlace.abv_le_one_iff] using hx _ hv
  rw [show x = x * a ^ i * (a⁻¹) ^ i by rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero i anz)]]
  exact mul_mem (Subalgebra.algebraMap_mem _ (⟨_, this⟩ : 𝓞 K))
    (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a⁻¹)) _)

end OAI.NumberTheory.Vojta.Geometry
