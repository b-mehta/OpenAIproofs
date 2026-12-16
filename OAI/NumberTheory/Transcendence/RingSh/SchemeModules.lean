module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.RingSh.DirectImage
public import OAI.NumberTheory.Transcendence.Sheets.Stalks
public import OAI.NumberTheory.Transcendence.TopSite.FunctorComparison
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import OAI.NumberTheory.Transcendence.TopSite.Coverage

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
