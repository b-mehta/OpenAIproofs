module

public import OAI.NumberTheory.Vojta.Geometry.Birational.Morphism
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y Z W : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Birat.isDominant (h : Birat f) : IsDominant f := by
  obtain ⟨_, i, _, _, _, _⟩ := h
  exact .of_comp i f

section

variable {p : W ⟶ X} {q : W ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}

lemma range_fst_of_isPullback (h : IsPullback p q a b) :
    Set.range p = a ⁻¹' Set.range b := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback h.flip Set.univ

lemma isDominant_fst_of_isPullback_open (h : IsPullback p q a b)
    (ha : IsOpenMap a) [IsDominant b] : IsDominant p := by
  constructor
  rw [DenseRange, range_fst_of_isPullback h]
  exact b.denseRange.preimage ha

end

lemma Birat.comp (hf : Birat f) (hg : Birat g) : Birat (f ≫ g) := by
  obtain ⟨U, i, _, _, _, _⟩ := hf
  obtain ⟨V, j, _, _, _, _⟩ := hg
  have hpb := IsPullback.of_hasPullback (i ≫ f) j
  have := isDominant_fst_of_isPullback_open hpb (i ≫ f).isOpenMap
  have := isDominant_fst_of_isPullback_open hpb.flip j.isOpenMap
  refine ⟨_, pullback.fst (i ≫ f) j ≫ i, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc i, pullback.condition_assoc]
  exact ⟨inferInstance, inferInstance⟩

lemma mem_isoLocus {y : Y} : y ∈ isoLocus f ↔ ∃ U : Y.Opens, IsIso (f ∣_ U) ∧ y ∈ U := by
  simp [isoLocus]

private lemma isIso_refine {W₁ W₂ : Scheme.{u}} {a : W₁ ⟶ Y} {b : W₂ ⟶ Y}
    {p : Z ⟶ W₁} {q : Z ⟶ X} (h : IsPullback q p f a)
    {p' : W ⟶ W₂} {q' : W ⟶ X} (h' : IsPullback q' p' f b)
    (hp : IsIso p') [IsOpenImmersion b] (hle : Set.range a ⊆ Set.range b) :
    IsIso p := by
  let t := IsOpenImmersion.lift b a hle
  have e : t ≫ b = a := IsOpenImmersion.lift_fac ..
  obtain ⟨s, hq, hp'⟩ := h'.exists_lift q (p ≫ t) (by rw [Category.assoc, e, h.w])
  have hpb : IsPullback s p p' t := .of_right (by rwa [hq, e]) hp' h'
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) hpb hp

lemma isIso_of_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) (hle : Set.range q ⊆ isoLocus f) : IsIso f' := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro z
  obtain ⟨U, e, hz⟩ := mem_isoLocus.mp (hle (Set.mem_range_self z))
  refine ⟨q ⁻¹ᵁ U, hz, isIso_refine ((isPullback_morphismRestrict ..).flip.paste_horiz h)
    (isPullback_morphismRestrict ..).flip e ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, x.2⟩, rfl⟩

lemma isIso_iff_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) [IsOpenImmersion q] :
    IsIso f' ↔ Set.range q ⊆ isoLocus f := by
  refine ⟨fun hi _ hy ↦ mem_isoLocus.mpr ⟨q.opensRange,
      isIso_refine (isPullback_morphismRestrict ..).flip h hi ?_, hy⟩,
    isIso_of_range_subset_isoLocus h⟩
  rintro _ ⟨x, rfl⟩
  exact x.2

lemma isIso_restrict_iff {U : Y.Opens} :
    IsIso (f ∣_ U) ↔ U ≤ isoLocus f := by
  simpa using isIso_iff_range_subset_isoLocus (isPullback_morphismRestrict f U).flip

instance (f : X ⟶ Y) : IsIso (f ∣_ isoLocus f) :=
  isIso_restrict_iff.mpr le_rfl

lemma exists_isPullback_lift_of_range_subset_isoLocus
    (q : Z ⟶ Y) (hle : Set.range q ⊆ isoLocus f) :
    ∃ i : Z ⟶ X, IsPullback i (𝟙 Z) f q := by
  have := isIso_of_range_subset_isoLocus (.of_hasPullback f q) hle
  refine ⟨inv (pullback.snd f q) ≫ pullback.fst f q,
    .of_iso_pullback ⟨?_⟩ (asIso (pullback.snd f q)).symm rfl ?_⟩
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
  · simp

lemma existsUnique_lift_of_range_subset_isoLocus
    (q : Z ⟶ Y) (hle : Set.range q ⊆ isoLocus f) :
    ∃! i : Z ⟶ X, i ≫ f = q := by
  obtain ⟨i, h⟩ := exists_isPullback_lift_of_range_subset_isoLocus q hle
  refine ⟨i, h.w.trans (Category.id_comp _), fun j hj ↦ ?_⟩
  obtain ⟨a, e, e'⟩ := h.exists_lift j (𝟙 Z) (hj.trans (Category.id_comp _).symm)
  rw [Category.comp_id] at e'
  rw [← e, e', Category.id_comp]

section

variable [IsSeparated f] [AlgebraicGeometry.IsReduced X]

lemma isPullback_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    IsPullback i (𝟙 Z) f j := by
  have h' : i ≫ f = 𝟙 Z ≫ j := h.trans (Category.id_comp _).symm
  obtain ⟨s, h₁, h₂⟩ := (IsPullback.of_hasPullback f j).exists_lift _ _ h'
  have : IsClosedImmersion (s ≫ pullback.snd f j) := by rw [h₂]; infer_instance
  have := IsClosedImmersion.of_comp s (pullback.snd f j)
  have : IsDominant (s ≫ pullback.fst f j) := by rw [h₁]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion s (pullback.fst f j)
  have := isReduced_of_isOpenImmersion (pullback.fst f j)
  have := IsSchemeTheoreticallyDominant.of_isDominant s
  have : IsIso s := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr s.ker_eq_bot
  exact .of_iso_pullback ⟨h'⟩ (asIso s) h₁ h₂

lemma range_subset_isoLocus_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    Set.range j ⊆ isoLocus f :=
  (isIso_iff_range_subset_isoLocus (isPullback_of_dominant_section h)).mp inferInstance

lemma Birat.dense_preimage_isoLocus (h : Birat f) :
    Dense (f ⁻¹ᵁ isoLocus f : Set X) := by
  obtain ⟨_, i, _, _, _, _⟩ := h
  refine i.denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  exact range_subset_isoLocus_of_dominant_section (i := i) rfl (Set.mem_range_self x)

end

end OAI.NumberTheory.Vojta.Geometry
