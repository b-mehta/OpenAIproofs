module

public import OAI.NumberTheory.Transcendence.Deep.Et.Strict
public import OAI.NumberTheory.Transcendence.Deep.Et.Basis
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Strict localization at a geometric point

For `x : X.GeomPt`:

* `x.O` is a strictly henselian ring, with local map
  `x.val : x.O →+* x.Ω`.
* `x.locMap : x.loc ⟶ X` is the structure morphism, where
  `x.loc` is an abbreviation for `Sp x.O`.
* `x.locPt : x.loc.GeomPt` is the canonical lift of x
  (see also `x.locLift`).
* `x.mapLoc f : x.loc ⟶ (x.push f).loc` for scheme maps f;
  an isomorphism if f is étale.
* `t.span : x.loc ⟶ Y` extends any lift t of x along an
  étale morphism `Y ⟶ X`.

See `factor_loc` and `loc_ext` for the universal property
of the strict localization; see also `cone_exists` and
`proj_ext` (limit of the neighborhood tower).
-/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y Z : Scheme.{0}} (x : X.GeomPt)

@[expose] public section

abbrev Idx := x.basis.Idx
def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)

@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _

lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)

lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])

end

private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)

public def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)

@[expose] public section

def O : Type := x.locRing

instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)

abbrev loc := Sp x.O

end

public def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i

@[expose] public section

@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm

lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩

lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩

lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩

def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)

@[reassoc (attr := simp)]
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    x.proj j ≫ x.basis.trans h = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))

lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), p j ≫ x.basis.trans e = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, f ≫ x.proj i = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]

lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, f ≫ x.proj i = g ≫ x.proj i) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]

def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  x.proj i ≫ x.basis.map i

@[reassoc (attr := simp)]
lemma proj_map (i : x.Idx) :
    x.proj i ≫ x.basis.map i = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = x.proj j ≫ x.basis.map j
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]

lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, Sp.map v ≫ x.proj i = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩

def val : x.O →+* x.Ω := x.val_exists.choose

lemma val_proj (i : x.Idx) : Sp.map x.val ≫ x.proj i = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i

lemma val_locMap : Sp.map x.val ≫ x.locMap = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]

def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩

@[implicit_reducible] def locPt : x.loc.GeomPt := x.locLift.up

@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up

@[reassoc (attr := simp)]
lemma locPt_locMap : x.locPt.hom ≫ x.locMap = x.hom := x.val_locMap

lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = Sp.map x.val ≫ x.proj i at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨x.proj j ≫ g, by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩

private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩

instance : StrictHenselian x.O := x.strict_aux.2
instance : IsLocalHom x.val := x.strict_aux.1

@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _

lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _

end
end OAI.NumberTheory.Transcendence.OverPoint

@[expose] public section
namespace OAI.NumberTheory.Transcendence

variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]

/-- A lifting property enjoyed by étale maps and strict localizations:
unique lifting with respect to any field-valued closed point
of a strictly local scheme. -/
class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v

namespace StrictUniqueLift

lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a := existsLift p h g a w

lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v := homExt p h w e

instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e

end StrictUniqueLift

namespace OverPoint

variable (x : X.GeomPt)

instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g (a ≫ x.proj i) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])

lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : u ≫ f = v ≫ f) (e : x.locPt.hom ≫ u = x.locPt.hom ≫ v) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e

namespace Lift

variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)

lemma span_exists : ∃ l : x.loc ⟶ Y, l ≫ f = x.locMap ∧ x.locPt.hom ≫ l = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)

def span : x.loc ⟶ Y := t.span_exists.choose

@[reassoc (attr := simp)] lemma span_fac : t.span ≫ f = x.locMap :=
  t.span_exists.choose_spec.1

@[reassoc (attr := simp)] lemma locPt_span : x.locPt.hom ≫ t.span = t.hom :=
  t.span_exists.choose_spec.2

lemma eq_span (u : x.loc ⟶ Y) (w : u ≫ f = x.locMap)
    (e : x.locPt.hom ≫ u = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])

@[reassoc]
lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : g ≫ f' = f) :
    (t.post g w).span = t.span ≫ g := by
  symm
  exact eq_span _ _ (by simp [w]) (by simp)

lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩

end Lift

@[reassoc (attr := simp)]
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = t.span ≫ i.left := t.span_post i.left i.w

variable (f : X ⟶ Y)

lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    l ≫ (x.push f).locMap = x.locMap ≫ f ∧
    x.locPt.hom ≫ l = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)

/-- Functoriality of strict localization. -/
def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose

@[reassoc (attr := simp)]
lemma mapLoc_locMap :
    x.mapLoc f ≫ (x.push f).locMap = x.locMap ≫ f :=
  (x.mapLoc_exists f).choose_spec.1

@[reassoc (attr := simp)]
lemma locPt_mapLoc :
    x.locPt.hom ≫ x.mapLoc f = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2

section
variable [StrictUniqueLift f]

@[reassoc (attr := simp)]
lemma mapLoc_span : x.mapLoc f ≫ (x.taut f).span = x.locMap :=
  x.ext_loc f (by simp) (by simp)

end

variable {x f}

variable (x f)

/-- Canonical point with values in the strict localization. -/
def locPoint : X.pt x.O := ⟨x.locMap⟩

@[simp]
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt

/-- Map from the local ring. -/
def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint

instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance

lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..

end OverPoint
end OAI.NumberTheory.Transcendence
