module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.Unramified
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Colon

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Blowup.Projection

/-! # Projection to projective space from a blowup

When a family of sections generates an ideal that becomes effective Cartier,
the corresponding map to projective space exists on the blowup.

* `PSpace.Incidence`: cross-relations for sections (not necessarily generating)
* `IsBlowup.exists_incidence`
* `IsBlowup.originProjection` blowing up the origin of affine space
-/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {T T' : Scheme.{0}} {ι : Type}

namespace PSpace

/-- Incidence equations. -/
def Incidence (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∀ i j, s i * f.rawMap (X j) = s j * f.rawMap (X i)

variable {f g : T ⟶ PSpace ι} {s t : ι → T.Raw}

lemma HasCoords.incidence (h : HasCoords f s) : Incidence f s :=
  h.cross (hasCoords_pull_X f)

namespace Incidence

lemma scale (h : Incidence f s) (a : T.Raw) :
    Incidence f (fun i ↦ a * s i) := fun i j ↦ by
  rw [mul_assoc, mul_assoc, h]

lemma comp (h : Incidence f s) (p : T' ⟶ T) :
    Incidence (p ≫ f) (fun i ↦ p.rawMap (s i)) := fun i j ↦ by
  rw [Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
    ← map_mul, h]

lemma of_scale {a : T.Raw} (h : Incidence f s)
    (hr : ∀ x, a x ∈ (T.Os x)⁰) (e : ∀ i, a * t i = s i) :
    Incidence f t := by
  intro i j
  have hs := h i j
  rw [← e, ← e, mul_assoc, mul_assoc] at hs
  exact funext fun x ↦ (mul_cancel_left_mem_nonZeroDivisors (hr x)).mp (congrFun hs x)

lemma hasCoords (h : Incidence f s) (hu : ∀ x : T, ∃ i, IsUnit (s i x)) :
    HasCoords f s :=
  (hasCoords_pull_X f).of_cross hu fun i j ↦ by
    rw [mul_comm, h, mul_comm]

lemma exists_scale (h : Incidence f s) :
    ∃ a, ∀ i, a * f.rawMap (X i) = s i := by
  have ex (x : T) : ∃ b, ∀ i, b * f.rawMap (X i) x = s i x := by
    obtain ⟨j,hj⟩ := (hasCoords_pull_X f).exists_isUnit x
    obtain ⟨b,eb⟩ := show _ ∣ s j x from hj.dvd
    refine ⟨b, fun i ↦ hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ← eb, mul_comm _ (s i x)]
    exact congrFun (h j i) x
  choose a ea using ex
  exact ⟨a, fun i ↦ funext fun x ↦ ea x i⟩

private lemma span_eq {a : T.Raw} (ea : ∀ i, a * f.rawMap (X i) = s i) (x : T) :
    Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {a x} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← ea]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
    rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,(congrFun (ea i) x).symm⟩)

lemma unique (h : Incidence f s) (h' : Incidence g s)
    (hc : ∀ x, PrincipalCartier (Ideal.span (Set.range fun j ↦ s j x))) :
    f = g := by
  obtain ⟨a,ea⟩ := h.exists_scale
  exact (hasCoords_pull_X f).unique
    ((h'.of_scale (fun x ↦ (hc x).of_le_span (span_eq ea x).le) ea).hasCoords
      (hasCoords_pull_X f).exists_isUnit)

end Incidence

lemma generates_of_span {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (h : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    ∃ t : ι → T.Raw, M.Generates t ∧ ∀ i, e * t i = s i := by
  have hd (i x) : e x ∣ s i x :=
    Ideal.mem_span_singleton.mp ((h x).le (Ideal.subset_span ⟨i,rfl⟩))
  choose t ht using hd
  have eq (i) : e * t i = s i := funext fun x ↦ (ht i x).symm
  refine ⟨t,⟨fun i ↦ he.div hr (by rw [eq]; exact hs i), fun x ↦ ?_⟩,eq⟩
  have pc : PrincipalCartier (Ideal.span {e x}) := ⟨_,hr x,rfl⟩
  obtain ⟨i,hi⟩ := pc.le_of_iSup (fun i ↦ Ideal.span {s i x})
    (by simpa only [Ideal.span_range_eq_iSup] using h x)
  rw [ht i x] at hi
  exact ⟨i,(span_le_mul_iff (hr x)).mp hi⟩

lemma exists_incidence {L : T.Line} {I : T.IdealSheafData}
    (hc : I.IsCartier) (hs : ∀ i, L.Reg (s i))
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! f, Incidence f s := by
  obtain ⟨N,e,he,ee⟩ := hc.exists_line
  obtain ⟨t,ht,et⟩ := generates_of_span (M := N⁻¹ * L) he
    (fun x ↦ (hc.principal x).of_le_span (ee x).le) (by rwa [mul_inv_cancel_left])
    (fun x ↦ (h x).symm.trans (ee x))
  have hi : Incidence ht.hom s := by rw [← funext et]; exact ht.hasCoords.incidence.scale e
  exact ⟨_,hi,fun _ hg ↦ (hi.unique hg (fun x ↦ (h x) ▸ hc.principal x)).symm⟩

lemma Incidence.lineMap_isomorphic (h : Incidence f s)
    {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (heq : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    (f.lineMap (O1 ι)).Isomorphic M := by
  obtain ⟨t,ht,et⟩ := generates_of_span he hr hs heq
  exact ((h.of_scale hr et).hasCoords ht.exists_isUnit).lineMap_isomorphic ht.reg

end PSpace

namespace Scheme.IdealSheafData

lemma stalk_comap_span {I : T.IdealSheafData} {s : ι → T.Raw}
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : T' ⟶ T) (y : T') :
    (I.comap p).stalk y = Ideal.span (Set.range fun i ↦ p.rawMap (s i) y) := by
  rw [stalk_comap, h, Ideal.map_span, ← Set.range_comp]
  rfl

namespace IsBlowup

variable {p : T' ⟶ T} {I : T.IdealSheafData} {s : ι → T.Raw}

lemma exists_incidence (h : I.IsBlowup p) {L : T.Line}
    (hs : ∀ i, L.Reg (s i)) (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! g, PSpace.Incidence g (fun i ↦ p.rawMap (s i)) :=
  PSpace.exists_incidence h.isCartier (fun i ↦ (hs i).pull p) (stalk_comap_span he p)

end IsBlowup

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end

end

/-! # Projective embeddings of blowups

If sections of some line bundle generate a center, the corresponding
map of the blowup into relative projective space is a closed immersion.
We argue by identifying the scheme-theoretic image: the incidence equations
descend to the image, implying that the center pulls back to a locally
principal ideal; a schematic density argument using the annihilator of this
ideal then shows it's Cartier.

Consequently blowups with finite-type center are proper. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

variable {T U : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle.Reg

variable {L : T.Line} {s t : T.Raw}

lemma zero_of_ker (h : L.Reg s) (p : U ⟶ T) (hp : p.ker = ⊥) (hs : p.rawMap s = 0) :
    s = 0 := by
  obtain ⟨I,e⟩ := Scheme.IdealSheafData.exists_ideal_line h
  have hi : I ≤ p.ker :=
    (p.le_ker_iff_stalk I).mpr fun x ↦ by
      rw [e, Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker.mpr (congrFun hs x)
  have hb : I = ⊥ := le_bot_iff.mp (hi.trans hp.le)
  funext y
  have hy := (e y).symm
  rw [hb, Scheme.IdealSheafData.stalk_bot] at hy
  exact Ideal.span_singleton_eq_bot.mp hy

lemma eq_of_ker (h : L.Reg s) (ht : L.Reg t) (p : U ⟶ T)
    (hp : p.ker = ⊥) (e : p.rawMap s = p.rawMap t) : s = t :=
  sub_eq_zero.mp ((h.sub ht).zero_of_ker p hp (by rw [map_sub, e, sub_self]))

end OAI.NumberTheory.Transcendence.LineBundle.Reg

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {ι : Type}

namespace PSpace.Incidence

variable {L : T.Line} {s : ι → T.Raw} {f : T ⟶ PSpace ι}

lemma of_ker (p : U ⟶ T) (hp : p.ker = ⊥) (hs : ∀ i, L.Reg (s i))
    (h : Incidence (p ≫ f) (fun i ↦ p.rawMap (s i))) :
    Incidence f s := by
  intro i j
  refine ((hs i).mul ((reg_X j).pull f)).eq_of_ker ((hs j).mul ((reg_X i).pull f)) p hp ?_
  rw [map_mul, map_mul, ← RingHom.comp_apply _ _ (X j),
    ← RingHom.comp_apply _ _ (X i), ← Hom.comp_rawMap]
  exact h i j

lemma exists_reg_scale (h : Incidence f s) (hs : ∀ i, L.Reg (s i)) :
    ∃ a : T.Raw, (L / f.lineMap (O1 ι)).Reg a ∧ ∀ i, a * f.rawMap (X i) = s i := by
  obtain ⟨a,e⟩ := h.exists_scale
  refine ⟨a,fun x ↦ ?_,e⟩
  obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
  apply OAI.NumberTheory.Transcendence.LineBundle.RegAt.of_mul _ (((reg_X i).pull f) x) hi
  rw [mul_div_cancel, mul_comm _ a, e]
  exact hs i x

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.span_mul
    (h : L.Generates s) (a : T.Raw) (x : T) :
    Ideal.span (Set.range fun i ↦ a x * s i x) = Ideal.span {a x} := by
  obtain ⟨i,hi⟩ := h.exists_isUnit x
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)

lemma isCartier (h : Incidence f s) (hs : ∀ i, L.Reg (s i))
    {I : T.IdealSheafData} (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : U ⟶ T) (hp : p.ker = ⊥) (hc : (I.comap p).IsCartier) :
    I.IsCartier := by
  obtain ⟨a,ha,ea⟩ := h.exists_reg_scale hs
  have e (x) : I.stalk x = Ideal.span {a x} := by
    simp_rw [he, ← ea]
    exact (generates_pull_X f).span_mul a x
  exact isCartier_of_comap p hp hc (fg_line ha e) (fun x ↦ ⟨_,e x⟩)

end PSpace.Incidence

private lemma ker_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) : f.toImage.ker = ⊥ := by
  have ke : f.imageι.ker = f.ker := f.ker.ker_subschemeι
  let i := f.toImage.imageι
  have le : (i ≫ f.imageι).ker ≤ f.imageι.ker := by
    rw [ke]
    have e : f.toImage.toImage ≫ i ≫ f.imageι = f := by simp [i]
    exact (map_bot _).ge.trans (((map_gc _).monotone_u bot_le).trans
      ((Hom.ker_comp _ _).ge.trans (congrArg Hom.ker e).le))
  let a := IsClosedImmersion.lift _ _ le
  have e : a ≫ i = 𝟙 _ := by
    rw [← cancel_mono f.imageι, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac ..
  apply le_bot_iff.mp
  have ei : i.ker = f.toImage.ker := f.toImage.ker.ker_subschemeι
  rw [← ei, ← map_bot i]
  exact ((map_gc _).monotone_u bot_le).trans
    ((Hom.ker_comp a i).ge.trans (by rw [e, ← map_bot, IdealSheafData.map_id]))

namespace Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {L : X.Line} {s : ι → X.Raw} {g : Y ⟶ PSpace ι}

private lemma iso_image (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i)))
    (j : T ⟶ X ⨯ PSpace ι) [Mono j] (q : Y ⟶ T)
    (hq : q.ker = ⊥) (e : q ≫ j = prod.lift p g) :
    IsIso q := by
  let r := j ≫ prod.fst
  let t := j ≫ prod.snd
  have er : q ≫ r = p := by unfold r; rw [← Category.assoc, e, prod.lift_fst]
  have et : q ≫ t = g := by unfold t; rw [← Category.assoc, e, prod.lift_snd]
  have hi : PSpace.Incidence t (fun i ↦ r.rawMap (s i)) := by
    refine .of_ker q hq (fun i ↦ (hs i).pull r) ?_
    simp only [et, ← RingHom.comp_apply, ← Hom.comp_rawMap, er]
    exact hg
  have hc := hi.isCartier (fun i ↦ (hs i).pull r) (stalk_comap_span he r)
    q hq (by rw [← comap_comp, er]; exact h.isCartier)

  obtain ⟨a,ea,-⟩ := h.universal r hc
  change a ≫ p = r at ea
  have ag := hg.comp a
  simp only [← RingHom.comp_apply, ← Hom.comp_rawMap, ea] at ag
  have ea' : a ≫ g = t :=
    ag.unique hi (fun x ↦ (stalk_comap_span he r x) ▸ hc.principal x)
  refine ⟨a, h.unique h.isCartier (by rw [Category.assoc, ea]; exact er)
    (Category.id_comp _), ?_⟩
  rw [← cancel_mono j, Category.assoc, e, Category.id_comp]
  exact prod.hom_ext (by rw [Category.assoc, prod.lift_fst]; exact ea)
    (by rw [Category.assoc, prod.lift_snd]; exact ea')

theorem isClosedImmersion_incidence (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i))) :
    IsClosedImmersion (prod.lift p g) := by
  have := iso_image h hs he hg (prod.lift p g).imageι _ (ker_toImage _) (Hom.toImage_imageι _)
  rw [← (prod.lift p g).toImage_imageι]
  infer_instance

lemma isProjective_of_span [Finite ι] (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    IsProjective p := by
  obtain ⟨g,hg,-⟩ := h.exists_incidence hs he
  exact ⟨ι,‹_›,g,h.isClosedImmersion_incidence hs he hg⟩

lemma _root_.AlgebraicGeometry.Scheme.IdealSheafData.FG.exists_span_raw
    [IsAffine X] (hf : I.FG) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, (1 : X.Line).Reg (s i)) ∧
      (∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨n,z,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hf U)
  change Ideal.span (Set.range z) = I.ideal U at e
  refine ⟨n,fun i ↦ X.rawOf ⊤ (z i),
    fun i x ↦ (X.regOn_rawOf ⊤ (z i) x trivial).line, fun x ↦ ?_⟩
  rw [← map_germOs_ideal I U x trivial, ← e, Ideal.map_span, ← Set.range_comp]
  simp only [X.rawOf_apply _ (show x ∈ (⊤ : X.Opens) from trivial)]
  rfl

lemma isProjective_of_isAffine [IsAffine X] (h : I.IsBlowup p) (hf : I.FG) :
    IsProjective p := by
  obtain ⟨_,_,hs,e⟩ := hf.exists_span_raw
  exact h.isProjective_of_span hs e

theorem proper (h : I.IsBlowup p) (hf : I.FG) : IsProper p := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) X.affineCover).mpr
    (fun i ↦ ?_)
  have := (h.baseChangeFlat (.of_hasPullback p (X.affineCover.f i))).isProjective_of_isAffine
    (hf.comap _)
  exact IsProjective.isProper (pullback.snd p (X.affineCover.f i))

end Scheme.IdealSheafData.IsBlowup

end AlgebraicGeometry
