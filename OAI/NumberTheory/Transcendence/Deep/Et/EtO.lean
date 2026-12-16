module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocFlat
public import OAI.NumberTheory.Transcendence.Deep.Et.Map
import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Schemes, charts and the structure sheaf on the étale site

* Morphisms from the strict localizations glue uniquely to a morphism
  of schemes provided they are étale locally represented by such.
* Charts on the small étale site are sheaves (subcanonicity).
* Ring sheaf `EtO X` with stalks the strict henselizations
  and sections identified with the usual global sections functor.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open OverPoint

variable {X Y Z : Scheme.{0}}

namespace EtSite

variable {U V W : X.EtChart} {ι : Type*}

lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)

/-- Cover criterion. -/
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩

set_option backward.isDefEq.respectTransparency false in
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), a ≫ f i = b ≫ f j →
      a.left ≫ g i = b.left ≫ g j) :
    ∃ l : U.left ⟶ Y, ∀ i, (f i).left ≫ l = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : p ≫ (f i).left = q ≫ (f j).left := pullback.condition
  have e : p ≫ g i = q ≫ g j := hg i j (.of (p ≫ (V i).hom)) ⟨p, rfl⟩
    ⟨q, show q ≫ (V j).hom = p ≫ (V i).hom by
      simpa using congrArg (· ≫ U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (pullback.lift a b h ≫ ·) e

lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.span ≫ a = t.span ≫ b) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]

lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.span ≫ g) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = t.span ≫ g := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = i.2.span ≫ l
  rw [← hu i, hg, span_res, Category.assoc, hl]

lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : g ≫ V.hom = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩

variable {D : Y.EtChart} {f : X ⟶ Y}

lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).over D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨i.left ≫ D.fst f, ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))

lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).over D).Global s ↔ ∃ g : X ⟶ D.left, g ≫ D.hom = f ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩

end EtSite

end OAI.NumberTheory.Transcendence
