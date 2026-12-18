module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep
public import OAI.NumberTheory.Transcendence.ModSh.Comparison
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Push
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sheaves.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Local
public import Mathlib.Topology.Sheaves.Functors
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import OAI.NumberTheory.Transcendence.TopSite.Coverage
public import OAI.NumberTheory.Transcendence.Sheets.Stalks
public import OAI.NumberTheory.Transcendence.TopSite.FunctorComparison
public import OAI.NumberTheory.Transcendence.ToposInterop.ChartMaps

section
-- merged from OAI.NumberTheory.Transcendence.RingSh.DirectImage

/-!
# Comparing ringed geometric morphisms and direct/inverse images

For `f : Geom X Y` with `φ : RingSh.Map f S R` (a morphism of ringed
(pointed) topoi) we have an adjunction between modules.
The `RingSh.Map` datum is equivalently the usual morphism into the
direct image ring.

If `f` is presented by a functor on chart categories (`Geom.Models`),
we have a corresponding morphism of Mathlib sheaves of rings
(`RingSh.Realization.Compatible`, `mapHom`; bijective correspondence
in a stable universe range). We identify pushforward and pullback of
modules with Mathlib's, compatibly with adjunction (`pushIso`, `pullIso`).
In particular:

* For a `ModSh.Map`, we have `pushArrow` the corresponding Mathlib
  module morphism to the pushforward; it is defined by the formula
  on sections one expects from the given stalk maps.
  This correspondence is bijective.
* We also have `pullArrow`, the adjoint Mathlib morphism.
* `IsPush` iff `pushArrow` an iso; `IsBC` iff `pullArrow` an iso.

The comparison results have natural stable universe constraints; when
working across several site/coefficients universes, the precise levels
may need to be given explicitly. `pullIso` etc take a right-adjointness
instance as required by the statement (Mathlib's pullback construction);
this is available by `Compatible.isRightAdjoint`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
open scoped RingSh.Realization

universe x y z a b v w

variable {X : Site.{x}} {Y : Site.{y}} {f : Geom X Y}
variable {R : RingSh.{x, a} X} {S : RingSh.{y, b} Y}

namespace RingSh.Map

variable (φ : RingSh.Map f S R)

@[implicit_reducible]
def pushFunctor : ModSh.{x, a, v} R ⥤ ModSh.{y, b, max x y v} S where
  obj := φ.pushMod
  map := φ.pushHom
  map_id := φ.pushHom_id
  map_comp u v := φ.pushHom_comp v u

@[implicit_reducible]
def pullFunctor : ModSh.{y, b, v} S ⥤ ModSh.{x, a, max a v} R where
  obj := φ.pullMod
  map := φ.pullHom
  map_id := φ.pullHom_id
  map_comp u v := φ.pullHom_comp v u

def pullPushHom (N : ModSh S) (M : ModSh R) :
    (φ.pullMod N).Hom M ≃ N.Hom (φ.pushMod M) :=
  ((φ.isBC_unitMod N).homEquiv M).trans ((φ.isPush_counitMod M).homEquiv N).symm

variable {N N' : ModSh S} {M M' : ModSh R}

lemma counitMod_pullPushHom (u : (φ.pullMod N).Hom M) (p : X.pt) (z : N (f p)) :
    φ.counitMod M p (φ.pullPushHom N M u (f p) z) = u p (φ.unitMod N p z) :=
  ((φ.unitMod N).postcomp u).counitMod_transpose p z

lemma pullPushHom_symm_unitMod (u : N.Hom (φ.pushMod M)) (p : X.pt) (z : N (f p)) :
    (φ.pullPushHom N M).symm u p (φ.unitMod N p z) = φ.counitMod M p (u (f p) z) :=
  ((φ.counitMod M).precomp u).fromPull_unitMod p z

lemma pullPushHom_comp_right (u : (φ.pullMod N).Hom M) (v : M.Hom M') :
    φ.pullPushHom N M' (v.comp u) = (φ.pushHom v).comp (φ.pullPushHom N M u) :=
  (φ.isPush_counitMod M').ext_hom (by simp [counitMod_pullPushHom, counitMod_pushHom])

lemma pullPushHom_symm_comp (u : N'.Hom N) (v : N.Hom (φ.pushMod M)) :
    (φ.pullPushHom N' M).symm (v.comp u) = ((φ.pullPushHom N M).symm v).comp (φ.pullHom u) :=
  (φ.isBC_unitMod N').ext_hom (by simp [pullPushHom_symm_unitMod, pullHom_unitMod])

/-- The adjunction for a morphism of ringed (pointed) toposes. -/
def modAdjunction :
    (φ.pullFunctor : ModSh.{y, b, max x y a v} S ⥤ _) ⊣ φ.pushFunctor :=
  Adjunction.mkOfHomEquiv {
    homEquiv := φ.pullPushHom
    homEquiv_naturality_left_symm := φ.pullPushHom_symm_comp
    homEquiv_naturality_right := φ.pullPushHom_comp_right }

lemma modAdjunction_homEquiv (N : ModSh.{y, b, max x y a v} S) (M : ModSh R) :
    (modAdjunction.{x, y, a, b, v} φ).homEquiv N M = φ.pullPushHom N M :=
  by rw [modAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

lemma pullPushHom_fromPull (u : ModSh.Map φ N M) :
    φ.pullPushHom N M u.fromPull = u.transpose :=
  (φ.isPush_counitMod M).ext_hom
    (by simp [counitMod_pullPushHom, u.fromPull_unitMod, u.counitMod_transpose])

end RingSh.Map

variable {J : GrothendieckTopology X.Obj} {K : GrothendieckTopology Y.Obj}
variable {R' : Sheaf J RingCat.{z}} {S' : Sheaf K RingCat.{z}}
variable {F : Y.Obj ⥤ X.Obj} [F.IsContinuous K J]

namespace RingSh.Realization

variable (e : Realization R R') (d : Realization S S') (m : f.Models F)
variable (φ : RingSh.Map f S R)

variable (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat K J).obj R')

/-- The ringed site map represents the given concrete ring map. -/
def Compatible : Prop :=
  ∀ (U : Y.Obj) (s : S'.obj.obj (op U)),
    e.app (F.obj U) (φ'.hom.app (op U) s) = φ.sec (m.sec U) (d.app U s)

/-! ## Pushforward and pullback of modules -/

variable {e d m φ φ'}

namespace Compatible

variable (h : Compatible e d m φ φ')
variable {N : ModSh.{y, b, max x y w} S} {M : ModSh.{x, a, max x y w} R}

def pushArrow (u : ModSh.Map φ N M) :
    d.modFunctor.obj N ⟶ (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  homMk (fun U => (u.sec (m.sec U)).toAddMonoidHom)
    (by
      intro U V i s
      change N.Sec U at s
      change u.sec _ (s.res i) = (u.sec _ s).res (F.map i)
      ext
      simp only [Sheets.Hom.res_app, ModSh.Map.sec_apply, m.natural])
    (by
      intro U r s
      change N.Sec U at s
      change u.sec (m.sec U) (d.app U r • s) =
        e.app _ (φ'.hom.app (op U) r) • u.sec (m.sec U) s
      rw [LinearMap.map_smulₛₗ, h U r])

def pushIsoApp (M : ModSh.{x, a, max x y w} R) :
    d.modFunctor.obj (φ.pushMod M) ≅
      (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  let v := pushArrow.{x, y, z, a, b, w} h (φ.counitMod M)
  have : IsIso v := (isIso_iff_bijective v).mpr (fun U => m.bijective_eval (a := M.sheets) U)
  asIso v

/-- Pushforward comparison. -/
def pushIso :
    (φ.pushFunctor : ModSh.{x, a, max x y w} R ⥤ _) ⋙ d.modFunctor ≅
      e.modFunctor ⋙ SheafOfModules.pushforward φ' :=
  NatIso.ofComponents (pushIsoApp.{x, y, z, a, b, w} h) (by
    intro M M' v
    ext U s
    exact Sheets.Hom.ext <| funext fun p => funext fun i =>
      φ.counitMod_pushHom v p ((show (φ.pushMod M).Sec U.unop from s)
        (f p) (m.sec _ p i)))

lemma pushArrow_eq (u : ModSh.Map φ N M) :
    pushArrow.{x, y, z, a, b, w} h u =
      d.modFunctor.map u.transpose ≫ (pushIsoApp.{x, y, z, a, b, w} h M).hom := by
  ext U s
  exact Sheets.Hom.ext <| funext fun p => funext fun i =>
    (u.counitMod_transpose p ((show N.Sec U.unop from s) (f p) (m.sec _ p i))).symm

variable [(SheafOfModules.pushforward.{max x y a w} φ').IsRightAdjoint]
variable {N : ModSh.{y, b, max x y a w} S} {M : ModSh.{x, a, max x y a w} R}

/-- Pullback comparison (the mate of pushforward comparison). -/
def pullIso :
    (d.modFunctor : ModSh.{y, b, max x y a w} S ⥤ _) ⋙ SheafOfModules.pullback φ' ≅
      φ.pullFunctor ⋙ e.modFunctor :=
  have : (e.modFunctor : ModSh.{x, a, max x y a w} R ⥤ _).IsEquivalence :=
    (modEquivalence.{x, max y a w} e).isEquivalence_functor
  ToposInterop.leftAdjointComparison (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)

def pullArrow (u : ModSh.Map φ N M) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ⟶ e.modFunctor.obj M :=
  ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).symm
    (pushArrow.{x, y, z, a, b, max a w} h u)

def pullIsoApp (N : ModSh.{y, b, max x y a w} S) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ≅ e.modFunctor.obj (φ.pullMod N) :=
  (pullIso.{x, y, z, a, b, w} h).app N

lemma pullArrow_eq (u : ModSh.Map φ N M) :
    pullArrow.{x, y, z, a, b, w} h u =
      (pullIsoApp.{x, y, z, a, b, w} h N).hom ≫ e.modFunctor.map u.fromPull := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).injective
  rw [pullArrow, _root_.Equiv.apply_symm_apply]
  have eq := ToposInterop.leftAdjointMap_adj (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)
    (X := N) (Y := M) u.fromPull
  have eh : ((Map.modAdjunction.{x, y, a, b, w} φ).homEquiv N M) u.fromPull = u.transpose := by
    rw [Map.modAdjunction_homEquiv.{x, y, a, b, w}]
    exact φ.pullPushHom_fromPull u
  rw [eh] at eq
  rw [pushArrow_eq.{x, y, z, a, b, max a w}]
  exact eq.symm

lemma isIso_pullArrow (u : ModSh.Map φ N M) :
    IsIso (pullArrow.{x, y, z, a, b, w} h u) ↔ u.IsBC := by
  rw [pullArrow_eq.{x, y, z, a, b, w}, isIso_comp_left_iff, isIso_iff_of_reflects_iso,
      u.isBC_iff_bijective_fromPull]
  exact ModSh.isIso_iff_bijective _

end Compatible

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end

end

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable {X Y Z : Scheme.{0}}
local instance (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint


namespace AlgebraicGeometry.Scheme

variable (X)

@[implicit_reducible]
def ringRealization : RingSh.Realization X.𝒪 X.ringCatSheaf where
  topology_eq := TopSite.topology_eq X
  app := X.secEquiv
  naturality := X.secEquiv_res

def modEquivalence : ModSh.{0, 0, 0} X.𝒪 ≌ X.Modules :=
  X.ringRealization.modEquivalence

abbrev modFunctor := X.modEquivalence.functor

def modUnitIso :
    X.modFunctor.obj X.𝒪.self ≅ .unit X.ringCatSheaf :=
  X.ringRealization.unitIso

variable (M : ModSh.{0, 0, 0} X.𝒪)

/-- Sections comparison. -/
def modSec (U : X.Opens) : Γ(X.modFunctor.obj M, U) ≃+ M.Sec U :=
  X.ringRealization.modSec M U

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.RingSh.Realization

/-- The Mathlib `PresheafOfModules` stalk action, for Scheme.Modules. -/
scoped instance (M : X.Modules) (x : X) :
    Module (X.Os x) (M.presheaf.stalk x) :=
  let M' : PresheafOfModules (X.presheaf ⋙ forget₂ _ RingCat) := M.val
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M'.presheaf x))

end OAI.NumberTheory.Transcendence.RingSh.Realization

namespace AlgebraicGeometry.Scheme

variable (X) (M : ModSh.{0, 0, 0} X.𝒪)

/-- Stalks comparison. -/
def modStalk (x : X) : (X.modFunctor.obj M).presheaf.stalk x ≃ₗ[X.Os x] M x where
  toAddEquiv := X.ringRealization.topModStalk M x
  map_smul' r s := X.ringRealization.topModStalk_smul_comm
    (R' := X.sheaf) M x (fun y => y) (fun _ _ _ => rfl) r s

lemma modStalk_germ (U : X.Opens) (x : X) (hx : x ∈ U) s :
    X.modStalk M x ((X.modFunctor.obj M).presheaf.germ U x hx s) =
      X.modSec M U s x ⟨hx⟩ :=
  X.ringRealization.topModStalk_germ M U x hx s

variable {M} {N : ModSh.{0, 0, 0} X.𝒪}

lemma modStalk_map (f : M.Hom N) (x : X) s :
    X.modStalk N x ((TopCat.Presheaf.stalkFunctor _ x).map
      (X.modFunctor.map f).mapPresheaf s) = f x (X.modStalk M x s) :=
  AbSh.topStalk_map f.toAbSh x s

namespace Hom

variable {X} (f : X ⟶ Y)

theorem map𝒪_compatible : X.ringRealization.Compatible Y.ringRealization
    (TopSite.model f.base) f.map𝒪 f.toRingCatSheafHom :=
  f.secEquiv_app

def modPushIso :
    f.map𝒪.pushFunctor ⋙ Y.modFunctor ≅ X.modFunctor ⋙ Modules.pushforward f :=
  f.map𝒪_compatible.pushIso

end Hom

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Scheme.Modules

variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {M M' : ModSh.{0, 0, 0} X.𝒪} {N N' : ModSh.{0, 0, 0} Y.𝒪} {P : ModSh.{0, 0, 0} Z.𝒪}
  (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

def schemePushArrow :
    Y.modFunctor.obj N ⟶ (pushforward f).obj (X.modFunctor.obj M) :=
  f.map𝒪_compatible.pushArrow u

def schemePullArrow :
    (pullback f).obj (Y.modFunctor.obj N) ⟶ X.modFunctor.obj M :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm u.schemePushArrow

lemma homEquiv_schemePullArrow :
    (pullbackPushforwardAdjunction f).homEquiv _ _ u.schemePullArrow = u.schemePushArrow :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _

lemma isIso_schemePullArrow : IsIso u.schemePullArrow ↔ u.IsBC :=
  f.map𝒪_compatible.isIso_pullArrow u

end OAI.NumberTheory.Transcendence.ModSh.Map
