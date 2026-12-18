module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic
public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RingHom.EssFiniteType
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

@[expose] public section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

section Transitivity

namespace Algebra

variable (R S A) [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

lemma subsingleton_h1Cotangent_iff_injective_mapBaseChange
    [Subsingleton (H1Cotangent R A)] :
    Subsingleton (H1Cotangent S A) ↔ Injective (mapBaseChange R S A) := by
  rw [← LinearMap.ker_eq_bot, (H1Cotangent.exact_δ_mapBaseChange R S A).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  refine ⟨fun _ => Subsingleton.elim .., fun h => subsingleton_of_forall_eq 0 fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ R S A x).mp (by rw [h]; rfl)
  rw [Subsingleton.elim y 0, map_zero]

/-- Formal smoothness of the last map iff cotangent map is split injective,
assuming the composite is formally smooth. -/
lemma formallySmooth_iff_split_mapBaseChange [FormallySmooth R A] :
    FormallySmooth S A ↔
    ∃ l : Ω[A⁄R] →ₗ[A] (A ⊗[S] Ω[S⁄R]), l ∘ₗ mapBaseChange R S A = LinearMap.id := by
  rw [formallySmooth_iff, and_comm,
    subsingleton_h1Cotangent_iff_injective_mapBaseChange R,
    Module.Projective.iff_split_of_projective _ (map_surjective R S A)]
  exact ((exact_mapBaseChange_map R S A).split_tfae'.out 1 2).trans
    (and_iff_right (map_surjective R S A))

lemma formallyUnramified_iff_surjective_mapBaseChange :
    FormallyUnramified S A ↔ Surjective (mapBaseChange R S A) := by
  refine ⟨fun _ x => (exact_mapBaseChange_map R S A x).mp (Subsingleton.elim ..), fun h =>
    ⟨subsingleton_of_forall_eq 0 fun y => ?_⟩⟩
  obtain ⟨x,rfl⟩ := map_surjective R S A y
  exact (exact_mapBaseChange_map R S A x).mpr (h x)

end Algebra

end Transitivity

namespace RingHom
open Module

section Algebra

variable [Algebra R A]

private lemma criteria :
    ((algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1) ∧
    ((algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤) := by
  let P := MvPolynomial ι R
  let g : P →ₐ[R] A := MvPolynomial.aeval z
  let := g.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' g.comp_algebraMap.symm
  let b := (mvPolynomialBasis R ι).baseChange A
  have hb (i : ι) : mapBaseChange R P A (b i) = D R A (z i) := by
    rw [Basis.baseChange_apply, mapBaseChange_tmul, one_smul, mvPolynomialBasis_apply, map_D]
    congr 1
    exact MvPolynomial.aeval_X _ _
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have : Algebra.FormallySmooth R A := formallySmooth_algebraMap.mp h.formallySmooth
    obtain ⟨l, hl⟩ := (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mp h
    refine ⟨this, b.repr.toLinearMap ∘ₗ l, fun i => ?_⟩
    rw [← hb, LinearMap.comp_apply, ← LinearMap.comp_apply l, hl]
    exact b.repr_self i
  · rintro ⟨_, l, hl⟩
    apply (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mpr
    refine ⟨b.repr.symm.toLinearMap ∘ₗ l, b.ext fun i => ?_⟩
    simp [hb, hl]
  · refine (Algebra.formallyUnramified_iff_surjective_mapBaseChange R P A).trans ?_
    rw [← show mapBaseChange R P A ∘ b = D R A ∘ z from funext hb,
      Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map,
      LinearMap.range_eq_top]

lemma formalCoord_iff :
    (algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1 :=
  criteria.1

lemma unramCoord_iff :
    (algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤ :=
  criteria.2

lemma FormalCoord.exists_linearMap (h : (algebraMap R A).FormalCoord z)
    {M : Type*} [AddCommMonoid M] [Module A M] (v : ι → M) :
    ∃ l : Ω[A⁄R] →ₗ[A] M, ∀ i, l (D R A (z i)) = v i := by
  obtain ⟨_, l, hl⟩ := formalCoord_iff.mp h
  exact ⟨Finsupp.linearCombination A v ∘ₗ l, by simp [hl]⟩

lemma FormalCoord.linearIndependent (h : (algebraMap R A).FormalCoord z) :
    LinearIndependent A (D R A ∘ z) := by
  obtain ⟨l, hl⟩ := h.exists_linearMap (Finsupp.basisSingleOne (R := A))
  exact .of_comp l (by
    rw [show l ∘ D R A ∘ z = _ from funext hl]
    exact Basis.linearIndependent _)

def FormalChart.basis (h : (algebraMap R A).FormalChart z) :
    Basis ι A Ω[A⁄R] :=
  .mk h.formalCoord.linearIndependent (unramCoord_iff.mp h.unramCoord).ge

lemma FormalChart.basis_apply (h : (algebraMap R A).FormalChart z) (i : ι) :
    h.basis i = D R A (z i) := by
  simp [basis]

lemma FormalChart.of_basis (hf : Algebra.FormallySmooth R A)
    (b : Basis ι A Ω[A⁄R]) (hb : ∀ i, b i = D R A (z i)) :
    (algebraMap R A).FormalChart z := by
  rw [formalChart_iff, formalCoord_iff, unramCoord_iff,
    ← show ⇑b = D R A ∘ z from funext hb]
  exact ⟨⟨hf, b.repr.toLinearMap, by simp [← hb]⟩, b.span_eq⟩

end Algebra

section

variable [Nontrivial A]

lemma FormalChart.rdim_eq (h : f.FormalChart z) : f.rdim = Nat.card ι := by
  let := f.toAlgebra
  exact finrank_eq_nat_card_basis (FormalChart.basis (R := R) h)

lemma FormalCoord.injective (h : f.FormalCoord z) : Injective z := by
  let := f.toAlgebra
  exact (FormalCoord.linearIndependent (R := R) h).injective.of_comp

lemma FormalCoord.finite (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    _root_.Finite ι := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  exact (FormalCoord.linearIndependent (R := R) h).finite

lemma FormalCoord.card_le (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    Nat.card ι ≤ f.rdim := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  have := h.finite ft
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact (FormalCoord.linearIndependent (R := R) h).fintype_card_le_finrank

end

lemma unramCoord_id (f : R →+* A) : f.UnramCoord (@_root_.id A) :=
  UnramCoord.of_ext fun _ _ _ _ _ _ _ _ _ he => RingHom.ext he

section Local

variable [IsLocalRing A]

lemma UnramCoord.exists_chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) :
    ∃ a : Fin f.rdim → ι, f.FormalChart (z ∘ a) := by
  let := f.toAlgebra
  have : Algebra.FormallySmooth R A := hf
  have : Algebra.EssFiniteType R A := ft
  obtain ⟨κ, a, b, hb⟩ := exists_basis_of_span_of_flat (D R A ∘ z) (unramCoord_iff.mp h)
  have hc : f.FormalChart (z ∘ a) := FormalChart.of_basis ‹_› b hb
  have := hc.formalCoord.finite ft
  rw [hc.rdim_eq]
  exact ⟨a ∘ (Finite.equivFin κ).symm, hc.reindex (Finite.equivFin κ).symm⟩

lemma FormallySmooth.exists_chart (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    ∃ z : Fin f.rdim → A, f.FormalChart z :=
  (unramCoord_id f).exists_chart h ft

lemma UnramCoord.chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) [_root_.Finite ι] (le : Nat.card ι ≤ f.rdim) :
    f.FormalChart z := by
  obtain ⟨a, ha⟩ := h.exists_chart hf ft
  have inj := ha.formalCoord.injective.of_comp
  have eq := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin] at eq
  let e := Equiv.ofBijective a ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Nat.card_fin _).trans (le_antisymm eq le)⟩)
  convert (show f.FormalChart (z ∘ e) from ha).reindex e.symm using 1
  ext
  simp

lemma FormalCoord.exists_chart_of_unramCoord (h : f.FormalCoord z) (ft : f.EssFiniteType)
    {t : κ → A} (ht : f.UnramCoord (Sum.elim z t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ, f.FormalChart (Sum.elim z (t ∘ a)) := by
  let p := algebraMap R (MvPolynomial ι R)
  let g := MvPolynomial.eval₂Hom f z
  have ge : g.comp p = f := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have gz : g ∘ MvPolynomial.X = z := funext (MvPolynomial.eval₂Hom_X' _ _)
  have gt : g.UnramCoord t :=
    .of_comp (f := p) (z := MvPolynomial.X) (by rw [ge, gz]; exact ht)
  obtain ⟨a, ha⟩ := gt.exists_chart h (.of_comp p (by rwa [ge]))
  have hp : p.FormalChart MvPolynomial.X := formalChart_X _ _
  have hc := hp.comp ha
  rw [ge, gz] at hc
  have := h.finite ft
  rw [hc.rdim_eq, Nat.card_sum, Nat.card_fin, Nat.add_sub_cancel_left]
  exact ⟨a, hc⟩

lemma FormalCoord.exists_chart (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    ∃ t : Fin (f.rdim - Nat.card ι) → A, f.FormalChart (Sum.elim z t) :=
  h.exists_chart_of_unramCoord ft (t := _root_.id)
    ((unramCoord_id f).mono fun a _ => ⟨.inr a, rfl⟩)

open IsLocalRing
local notation "k" => ResidueField A

lemma FormalCoord.of_linearIndependent [Algebra R A] [Algebra.EssFiniteType R A]
    (hf : Algebra.FormallySmooth R A)
    (li : LinearIndependent k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z)) :
    (algebraMap R A).FormalCoord z := by
  have := li.finite
  have : Free A Ω[A⁄R] := free_of_flat_of_isLocalRing
  let p := Finsupp.linearCombination A (D R A ∘ z)
  let b := (Finsupp.basisSingleOne (R := A) (ι := ι)).baseChange k
  have he : (p.baseChange k).comp b.repr.symm.toLinearMap =
      Finsupp.linearCombination k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z) := by
    ext i
    simp [b, p]
  have hi : Injective (p.baseChange k) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, ← he] at li
    intro x y h
    obtain ⟨x,rfl⟩ := b.repr.symm.surjective x
    obtain ⟨y,rfl⟩ := b.repr.symm.surjective y
    exact congrArg _ (li h)
  obtain ⟨l, hl⟩ := (split_injective_iff_lTensor_residueField_injective p).mpr hi
  rw [formalCoord_iff]
  refine ⟨hf, l, fun i => ?_⟩
  simpa [p] using LinearMap.congr_fun hl (Finsupp.single i 1)

variable [Algebra R A] [Algebra.EssFiniteType R A]
    {K : Type*} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]

/-- Test independence by individual dual vectors over any residue extension. -/
lemma FormalCoord.of_dual [DecidableEq ι] (hf : Algebra.FormallySmooth R A)
    (h : ∀ i, ∃ l : Ω[A⁄R] →ₗ[A] K, ∀ j, l (D R A (z j)) = if j = i then 1 else 0) :
    (algebraMap R A).FormalCoord z := by
  let := (ResidueField.lift (algebraMap A K)).toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun _ => rfl
  apply of_linearIndependent hf
  rw [linearIndependent_iff']
  intro t w e i hi
  obtain ⟨l, hl⟩ := h i
  apply (algebraMap k K).injective
  simpa [hl, ite_smul, smul_ite, Algebra.smul_def, hi] using congrArg (l.liftBaseChange k) e

lemma FormalCoord.of_linearMap [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    (hf : Algebra.FormallySmooth R A)
    (h : ∀ v : ι → S, ∃ l : Ω[A⁄R] →ₗ[A] S, ∀ i, l (D R A (z i)) = v i) :
    (algebraMap R A).FormalCoord z := by
  classical
  have : IsLocalHom (algebraMap A (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq A S]
    change IsLocalHom ((residue S).comp _)
    infer_instance
  refine of_dual (K := ResidueField S) hf fun i => ?_
  obtain ⟨l, hl⟩ := h (fun j => if j = i then 1 else 0)
  exact ⟨(IsScalarTower.toAlgHom A S (ResidueField S)).toLinearMap.comp l,
    fun j => by simp [hl, apply_ite]⟩

/-- Nakayama in dual form. -/
lemma _root_.IsLocalRing.span_eq_top_of_dual_field {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Finite A M] {v : ι → M}
    (h : ∀ l : M →ₗ[A] K, (∀ i, l (v i) = 0) → l = 0) :
    Submodule.span A (Set.range v) = ⊤ := by
  let N := Submodule.span A (Set.range v)
  rw [← Submodule.Quotient.subsingleton_iff, ← subsingleton_tensorProduct (R := A)]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨x, rfl⟩ := ((TensorProduct.mk_surjective A (M ⧸ N) k
    Ideal.Quotient.mk_surjective).comp N.mkQ_surjective) x
  let b := Free.chooseBasis k (k ⊗[A] (M ⧸ N))
  apply b.repr.injective
  ext j
  let e : k →ₐ[A] K := ⟨ResidueField.lift (algebraMap A K), fun _ => rfl⟩
  have he := h (e.toLinearMap ∘ₗ ((b.coord j).restrictScalars A) ∘ₗ
    TensorProduct.mk A k _ 1 ∘ₗ N.mkQ) (fun i => by
      have : N.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
        (Submodule.subset_span ⟨i, rfl⟩)
      simp only [LinearMap.comp_apply, this, map_zero])
  rw [map_zero, Finsupp.zero_apply]
  apply e.injective
  rw [map_zero]
  exact LinearMap.congr_fun he x

lemma UnramCoord.of_linearMap
    (h : ∀ l : Ω[A⁄R] →ₗ[A] K, (∀ i, l (D R A (z i)) = 0) → l = 0) :
    (algebraMap R A).UnramCoord z :=
  unramCoord_iff.mpr (span_eq_top_of_dual_field (v := D R A ∘ z) h)

end Local

end RingHom
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Relative dimension at smooth points

Here we relate the (differential) definition of `rdim` to
tangent spaces, and use tangent spaces to compute it.
-/

public section

open Module
open scoped TensorProduct KaehlerDifferential

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [IsLocalRing A] {f : R →+* A}

lemma FormallySmooth.basis_tangent (h : f.FormallySmooth) (he : f.EssFiniteType) (x : A →+* B) :
    Nonempty (Basis (Fin f.rdim) B (f.Tangent x)) := by
  algebraize [f, x]
  have : Free A Ω[A⁄R] := Module.free_of_flat_of_isLocalRing
  exact ⟨((finBasis A Ω[A⁄R]).baseChange B).dualBasis.map (Tangent.dualEquiv R A B)⟩

lemma FormallySmooth.finrank_tangent (h : f.FormallySmooth) (he : f.EssFiniteType)
    [Nontrivial B] (x : A →+* B) : finrank B (f.Tangent x) = f.rdim := by
  obtain ⟨b⟩ := h.basis_tangent he x
  rw [finrank_eq_card_basis b, Fintype.card_fin]

lemma FormalChart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → A}
    (h : f.FormalChart z) (he : f.EssFiniteType) :
    f.rdim = Nat.card ι := by
  rw [← h.formallySmooth.finrank_tangent he (RingHom.id A),
    (LinearEquiv.ofBijective _ (h.bijective_evalPi _)).finrank_eq]
  let := Fintype.ofFinite ι
  rw [finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma SmoothAt.basis_tangent (h : f.SmoothAt a.support) :
    Nonempty (Basis (Fin (f.rdim a.support)) A (f.Tangent a)) :=
  h.formal.basis_tangent h.fpAt.essFiniteType a.evalOs

lemma SmoothAt.finrank_tangent (h : f.SmoothAt a.support) :
    finrank A (f.Tangent a) = f.rdim a.support :=
  h.formal.finrank_tangent h.fpAt.essFiniteType a.evalOs

lemma Chart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    f.rdim x = Nat.card ι :=
  h.formal.rdim h.fpAt.essFiniteType

lemma EtaleAt.rdim (h : f.EtaleAt x) : f.rdim x = 0 := by
  simpa using ((chart_empty (z := Empty.elim)).mpr h).rdim

private lemma rdim_comp_support (hf : f.SmoothAt a.support) (hg : g.SmoothAt (f a.support)) :
    (f ≫ g).rdim a.support = f.rdim a.support + g.rdim (f a.support) := by
  have hg' : g.SmoothAt (f.pt a).support := by rwa [pt.support_pt]
  obtain ⟨b⟩ := hf.basis_tangent
  obtain ⟨c⟩ := hg'.basis_tangent
  have : Free A (g.Tangent (f.pt a)) := Free.of_basis c
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id
    (hf.surjective_relD (g := g) rfl rfl)
  obtain ⟨e, _⟩ := (exact_vertIncl_relD f g rfl rfl).splitSurjectiveEquiv
    (vertIncl_injective f g _ _) ⟨l, hl⟩
  rw [← (hf.comp hg).finrank_tangent, e.finrank_eq, finrank_eq_card_basis (b.prod c)]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pt.support_pt]

lemma SmoothAt.rdim_comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) := by
  rw [← pt.support_ptOs x] at hf hg ⊢
  exact rdim_comp_support hf hg

lemma rdim_comp (f : X ⟶ S) (g : S ⟶ T) [Smooth f] [Smooth g] (x : X) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) :=
  (f.smoothAt x).rdim_comp (g.smoothAt _)

lemma rdim_of_etale (f : X ⟶ S) [Etale f] (x : X) : f.rdim x = 0 :=
  (f.etaleAt x).rdim

end AlgebraicGeometry.Scheme.Hom
end

end

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology

namespace RingHom
open Function

variable {R A B K : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Field K]
    {f : R →+* A} {ι : Type*} {z : ι → A}

lemma formalCoord_iff_surjective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalCoord z ↔ Surjective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.surjective_evalPi x, fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom x›
  refine FormalCoord.of_linearMap (R := R) (S := B) hf fun v => ?_
  obtain ⟨d, hd⟩ := h v
  obtain ⟨l, rfl⟩ := (Tangent.cotangentEquiv R A B).surjective d
  exact ⟨l, fun i => (Tangent.cotangentEquiv_apply ..).symm.trans (congrFun hd i)⟩

lemma unramCoord_iff_injective_evalPi (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.UnramCoord z ↔ Injective (Tangent.evalPi f x z) := by
  refine ⟨fun h _ _ e => h.ext_tangent (congrFun e), fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A K) := ‹IsLocalHom x›
  refine UnramCoord.of_linearMap (R := R) (K := K) fun l hl =>
    (Tangent.cotangentEquiv R A K).injective (h ?_)
  rw [map_zero, map_zero]
  exact funext fun i => (Tangent.cotangentEquiv_apply l (z i)).trans (hl i)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.card_le (h : f.Coord x z) : Nat.card ι ≤ f.rdim x :=
  h.formal.card_le h.fpAt.essFiniteType

lemma Coord.exists_chart (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Os x, f.Chart x (Sum.elim z t) := by
  obtain ⟨t, ht⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨t, h.fpAt, ht⟩

lemma Chart.rdim_eq (h : f.Chart x z) : f.rdim x = Nat.card ι :=
  h.formal.rdim_eq

lemma SmoothAt.exists_chart (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Os x, f.Chart x z := by
  obtain ⟨z, hz⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨z, h.fpAt, hz⟩

lemma SmoothAt.exists_chart_raw (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Raw,
      (∀ i, X.RegAt x (z i)) ∧ f.Chart x (fun i => z i x) := by
  obtain ⟨z, hz⟩ := h.exists_chart
  choose t ht et using fun i => X.exists_regAt (z i)
  exact ⟨t, ht, by simpa only [et]⟩

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

end AlgebraicGeometry.Scheme.Hom
