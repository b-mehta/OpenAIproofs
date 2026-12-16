module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Base-changing projective and quasi-projective morphisms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y S X' S' : Scheme.{0}}

section BaseChange

variable {f : X ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}

lemma isPullback_prodLift_of_isPullback (sq : IsPullback a f' f b) (g : X ⟶ Y) :
    IsPullback a (prod.lift f' (a ≫ g)) (prod.lift f g) (prod.map b (𝟙 Y)) := by
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst) (h₃₁ := b) ?_ ?_ ?_
  · rw [prod.lift_fst, prod.lift_fst]; exact sq
  · ext <;> simp [sq.w]
  · refine IsPullback.of_right ?_ (prod.map_fst ..) (IsPullback.of_hasBinaryProduct' S Y).flip
    rw [prod.map_snd, Category.comp_id, terminal.comp_from]
    exact (IsPullback.of_hasBinaryProduct' S' Y).flip

lemma IsProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsProjective f) : IsProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩

instance [IsProjective f] : IsProjective (pullback.fst b f) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsProjective f›

end BaseChange

variable (f : X ⟶ Y) (g : Y ⟶ S)

lemma IsQuasiProjective.of_comp [QuasiSeparated g] [h : IsQuasiProjective (f ≫ g)] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    have : IsImmersion (prod.lift f u ≫ prod.map g (𝟙 _)) := by
      convert hu using 1
      ext <;> simp
    exact ⟨ι, ‹_›, u, IsImmersion.of_comp _ (prod.map g (𝟙 _))⟩
  quasiCompact :=
    letI := h.quasiCompact
    QuasiCompact.of_comp f g

lemma IsProjective.of_comp [IsSeparated g] [IsProjective (f ≫ g)] :
    IsProjective f := by
  obtain ⟨hq, hp⟩ := (isProjective_iff (f ≫ g)).mp inferInstance
  exact (isProjective_iff f).mpr
    ⟨IsQuasiProjective.of_comp f g, IsProper.of_comp f g⟩

end AlgebraicGeometry
