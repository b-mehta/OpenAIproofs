module

public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Generates
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
public import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

section
-- merged from OAI.NumberTheory.Transcendence.DiffSh.Universal

/-!
# Universal property of differential sheaf

For any of our differential calculi, the 1-forms represent sheaf derivations
satisfying the stated relations (including log, base-relative, chain rules as
appropriate). In the ordinary case (or more generally strict relative) the
log part can be left out.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A} (D : DiffSh P)

variable (N : ModSh A)

@[ext] structure Derivation where
  dx : A.sheets.Hom N.sheets
  dlog : P.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsDeriv (RingHom.id _) (dx p) (dlog p)

@[ext] structure OrdinaryDerivation where
  dx : A.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsOrd (RingHom.id _) (dx p)

def derivation : D.Derivation D.omega where
  dx := ⟨_, D.map_dx⟩
  dlog := ⟨_, D.map_dlog⟩
  spec p := (D.stalk p).isDeriv

variable {D N}

def Derivation.postcomp {M : ModSh A} (δ : D.Derivation N) (f : N.Hom M) :
    D.Derivation M where
  dx := Sheets.Hom.comp ⟨_, f.good⟩ δ.dx
  dlog := Sheets.Hom.comp ⟨_, f.good⟩ δ.dlog
  spec p := (δ.spec p).map (f p)

def Derivation.ordinary (δ : D.Derivation N) : D.OrdinaryDerivation N :=
  ⟨δ.dx, fun p => (δ.spec p).isOrd⟩

variable {Y : Site} {B : RingSh Y} {Q : PrelogSh B}
  {f : Geom X Y} {a : RingSh.Map f B A} {φ : Q.Map P a}

lemma generates_dx (h : φ.IsStrict) :
    (rel φ).omega.Generates A.sheets (fun p => ((rel φ).stalk p).dx) where
  good := (rel φ).map_dx
  span p := by
    refine top_unique (fun w hw => ?_)
    clear hw
    obtain ⟨w,rfl⟩ := (Diff.rel_ordinary_bijective (h p)).surjective w
    induction w using Diff.triv_induction with
    | dx a =>
      exact Submodule.subset_span ⟨a, (((rel φ).stalk p).ordinary_allows.omegaMap_dx a).symm⟩
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem ordinary_universal (h : φ.IsStrict) (N : ModSh A) :
    Function.Bijective (fun f : (rel φ).omega.Hom N =>
      ((rel φ).derivation.postcomp f).ordinary) := by
  constructor
  · intro f g e
    refine ModSh.Hom.ext (funext fun p => LinearMap.ext_on ((generates_dx h).span p) ?_)
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun δ => δ.dx p x) e
  · intro δ
    choose τ d using fun p => Diff.IsOrd.rel_lift (δ.spec p) (h p)
    refine ⟨⟨fun p => (d p).lift, ?_⟩, ?_⟩
    · exact ((generates_dx h).map_iff N _).mpr fun _ _ k =>
        (δ.dx.map k).congr fun p _ => ((d p).lift_dx _).symm
    · ext p a; exact (d p).lift_dx a

end OAI.NumberTheory.Transcendence.DiffSh
end
end

end

/-!
# Identification of our Kähler differential sheaf

After the established equivalence `Scheme.modEquivalence`, a Mathlib
presheaf derivation universal for maps to sheaves. (Not asserting
universality for presheaves.) Thus actual relative Kähler differentials.
-/

@[expose] public section
noncomputable section

namespace AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

variable {X S : Scheme.{0}} (f : X ⟶ S)

/-- Type of derivations for a Mathlib sheaf of modules. -/
abbrev RelDerivation (M : X.Modules) :=
  PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c

namespace RelDerivation

variable {f} {M N P : X.Modules}

def post (d : RelDerivation f M) (u : M ⟶ N) : RelDerivation f N :=
  d.postcomp u.val

lemma post_id (d : RelDerivation f M) : d.post (𝟙 _) = d := by ext; rfl

lemma post_comp (d : RelDerivation f M) (u : M ⟶ N) (v : N ⟶ P) :
    d.post (u ≫ v) = (d.post u).post v := by ext; rfl

/-- Universal property of Kähler differential sheaf. -/
def Universal (d : RelDerivation f M) : Prop :=
  ∀ N, Function.Bijective (d.post (N := N))

lemma universal_of_realized (d : RelDerivation f M)
    (h : ∀ N, Function.Bijective (d.post (N := X.modFunctor.obj N))) :
    d.Universal := by
  intro N
  let i : X.modFunctor.obj (X.modEquivalence.inverse.obj N) ≅ N := X.modEquivalence.counitIso.app N
  constructor
  · intro u v e
    rw [← cancel_mono i.inv]
    exact (h _).injective (by rw [post_comp, post_comp, e])
  · intro e
    obtain ⟨u, hu⟩ := (h _).surjective (e.post i.inv)
    exact ⟨u ≫ i.hom, by rw [post_comp, hu, ← post_comp, i.inv_hom_id, post_id]⟩

end RelDerivation

variable {f} {M N : ModSh.{0,0,0} X.𝒪} {P : PrelogSh X.𝒪} {Q : PrelogSh S.𝒪}
  {φ : Q.Map P f.map𝒪}

private abbrev ODer (φ : Q.Map P f.map𝒪) (N : ModSh X.𝒪) :=
  (DiffSh.rel φ).OrdinaryDerivation N

private abbrev dApp (δ : ODer φ N) (U : X.Opens) (a : Γ(X,U)) : N.Sec U :=
  δ.dx.comp (X.secEquiv U a)

private def toRel (δ : ODer φ N) : RelDerivation f (X.modFunctor.obj N) where
  d {U} := AddMonoidHom.mk' (dApp δ U.unop) (by
    intro a b
    unfold dApp
    refine (congrArg δ.dx.comp (map_add (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).add _ _))
  d_mul {U} a b := by
    change dApp δ U.unop (a*b) =
      (X.secEquiv U.unop a) • (dApp δ U.unop b) + (X.secEquiv U.unop b) • (dApp δ U.unop a)
    unfold dApp
    refine (congrArg δ.dx.comp (map_mul (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).mul _ _)
  d_map i x := congrArg δ.dx.comp (X.secEquiv_res i.unop x)
  d_app {V} a := by
    change δ.dx.comp (X.secEquiv (f ⁻¹ᵁ V.unop) (f.app V.unop a)) = 0
    rw [f.secEquiv_app]
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).const ⟨_,rfl⟩)

open Opposite

private def onApp (d : RelDerivation f (X.modFunctor.obj N)) (U : X.Opens) :
    Γ(X,U) →+ N.Sec U :=
  d.d (X := op U)

private lemma onApp_map (d : RelDerivation f (X.modFunctor.obj N)) {U V : X.Opens}
    (i : V ⟶ U) (a) :
    onApp d V (X.presheaf.map i.op a) = Sheets.Hom.res (onApp d U a) i :=
  d.d_map i.op a

private lemma toRel_bijective (φ : Q.Map P f.map𝒪) :
    Function.Bijective (fun δ : ODer φ N => toRel δ) := by
  constructor
  · intro δ ε e
    ext p a
    obtain ⟨U,x,s,rfl⟩ := X.𝒪.sheets.exists_sec a
    obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
    exact congrArg (fun d => (onApp d U a).app p x) e
  · intro d
    let g : X.𝒪.sheets.Hom N.sheets :=
      Sheets.ofCharts (fun U s => onApp d U ((X.secEquiv U).symm s)) (by
        intro U V i s
        exact (congrArg (onApp d V) ((X.secEquiv V).symm_apply_eq.mpr (by
          rw [X.secEquiv_res, RingEquiv.apply_symm_apply]))).trans (onApp_map d i _))
    have h (U : X.Opens) (a) :
        g.comp (X.secEquiv U a) = onApp d U a :=
      (Sheets.ofCharts_comp _ _ _).trans (congrArg (onApp d U) ((X.secEquiv U).symm_apply_apply a))
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro p
      constructor
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e := h U (a + b)
        rw [map_add, map_add, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e : g.comp (X.secEquiv U (a*b)) = (X.secEquiv U a) • onApp d U b +
            (X.secEquiv U b) • onApp d U a :=
          (h U (a*b)).trans (d.d_mul (X := op U) a b)
        rw [map_mul, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · rintro _ ⟨x,rfl⟩
        obtain ⟨V,v,s,rfl⟩ := S.𝒪.sheets.exists_sec x
        obtain ⟨a,rfl⟩ := (S.secEquiv V).surjective s
        have e : g.comp (X.secEquiv (f ⁻¹ᵁ V) (f.app V a)) = 0 :=
          (h _ _).trans (d.d_app (X := op V) a)
        rw [f.secEquiv_app] at e
        exact congrArg (fun s => s.app p v) e
      · exact False.elim
    · ext U a; exact h _ _

@[no_expose] def relativeDx (φ : Q.Map P f.map𝒪) :
    RelDerivation f (X.modFunctor.obj (DiffSh.rel φ).omega) :=
  toRel (DiffSh.rel φ).derivation.ordinary

theorem relativeDx_universal (h : φ.IsStrict) : (relativeDx φ).Universal := by
  refine (relativeDx φ).universal_of_realized (fun N => ?_)
  have hb : Function.Bijective
      (fun u : (DiffSh.rel φ).omega.Hom N => (relativeDx φ).post (X.modFunctor.map u)) :=
    (toRel_bijective φ).comp (DiffSh.ordinary_universal h _)
  exact (Function.Bijective.of_comp_iff _
    ⟨X.modFunctor.map_injective, X.modFunctor.map_surjective⟩).mp hb

end AlgebraicGeometry.Scheme
