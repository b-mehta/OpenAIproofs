module

public import OAI.NumberTheory.Transcendence.ToposInterop.Sheaves
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.Ring.Limits
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
public import OAI.NumberTheory.Transcendence.ToposInterop.AbelianSheaves

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v w

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

/-! ## Lifting binary operations -/

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C} {p : S.pt}

lemma exists_sec₂ (a : Sheets A) (b : Sheets B) (x : A p) (y : B p) :
    ∃ (U : S.Obj) (i : S.ptOver U p) (s : a.Sec U) (t : b.Sec U),
      s p i = x ∧ t p i = y := by
  obtain ⟨U, i, s, rfl⟩ := a.exists_sec x
  obtain ⟨V, j, f, rfl, t, rfl⟩ := b.exists_sec_over i y
  exact ⟨V, j, s.res f, t, rfl, rfl⟩

lemma exists_sec₃ (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (x : A p) (y : B p) (z : C p) :
    ∃ (U : S.Obj) (i : S.ptOver U p) (s : a.Sec U) (t : b.Sec U) (v : c.Sec U),
      s p i = x ∧ t p i = y ∧ v p i = z := by
  obtain ⟨U, i, s, t, rfl, rfl⟩ := a.exists_sec₂ b x y
  obtain ⟨V, j, f, rfl, v, rfl⟩ := c.exists_sec_over i z
  exact ⟨V, j, s.res f, t.res f, v, rfl, rfl, rfl⟩

lemma exists_op (m : ∀ U, a.Sec U → b.Sec U → c.Sec U)
    (h : ∀ ⦃U V⦄ (f : V ⟶ U) s t, m V (s.res f) (t.res f) = (m U s t).res f) :
    ∃ op : ∀ p, A p → B p → C p, a.Map₂ b c op ∧
      ∀ (U : S.Obj) (s : a.Sec U) (t : b.Sec U) p x,
        op p (s p x) (t p x) = m U s t p x := by
  let F := (Sh.mk _ a).presheaf
  let G := (Sh.mk _ b).presheaf
  let op (p : S.pt) : A p → B p → C p := fun x y =>
    S.germLift₂ F G (fun U i s t => m U s t p i)
      (fun U V f i s t => congrArg (fun z : c.Sec V => z p i) (h f s t))
      (secLift (a := a) (fun _ => S.germ F) (fun _ _ => S.germ_map F) x)
      (secLift (a := b) (fun _ => S.germ G) (fun _ _ => S.germ_map G) y)
  have eq (U : S.Obj) (s : a.Sec U) (t : b.Sec U) p x :
      op p (s p x) (t p x) = m U s t p x := by
    dsimp only [op]
    erw [secLift_app, secLift_app, Site.germLift₂_germ]
  exact ⟨op, fun U s t hs ht =>
    (m U (a.mkSec s hs) (b.mkSec t ht)).good.congr
      (fun p x => (eq U _ _ p x).symm), eq⟩

end Sheets

/-- Module structures on sections lift to module structures on stalks. -/
lemma AbSh.exists_module (A : AbSh S) (R : RingSh S) [∀ U, Module (R.Sec U) (A.Sec U)]
    (h : ∀ ⦃U V : S.Obj⦄ (f : V ⟶ U) (r : R.Sec U) (s : A.Sec U),
      (r • s).res f = r.res f • s.res f) :
    ∃ _ : ∀ p, Module (R p) (A.stalk p),
      R.sheets.HasSMul A.sheets ∧
      ∀ (U : S.Obj) (r : R.Sec U) (s : A.Sec U) p x, r p x • s p x = (r • s) p x := by
  obtain ⟨m, hm, eq⟩ := Sheets.exists_op
    (fun U (r : R.Sec U) (s : A.Sec U) => r • s) (fun _ _ f r s => (h f r s).symm)
  let inst (p) : SMul (R p) (A.stalk p) := ⟨m p⟩
  change ∀ U (r : R.Sec U) (s : A.Sec U) p x, r p x • s p x = (r • s) p x at eq
  have ra U (r r' : R.Sec U) p x : r p x + r' p x = (r + r') p x := rfl
  have sa U (s s' : A.Sec U) p x : s p x + s' p x = (s + s') p x := rfl
  refine ⟨fun p => {
    one_smul x := by
      obtain ⟨U, i, s, rfl⟩ := A.sheets.exists_sec x
      change (1 : R.Sec U) p i • s p i = _
      rw [eq, one_smul]
    mul_smul x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ R.sheets A.sheets x y z
      change (s*t) p i • v p i = _
      rw [eq, eq, eq, mul_smul]
    smul_zero x := by
      obtain ⟨U, i, s, rfl⟩ := R.sheets.exists_sec x
      change s p i • (0 : A.Sec U) p i = _
      rw [eq, smul_zero]; rfl
    zero_smul x := by
      obtain ⟨U, i, s, rfl⟩ := A.sheets.exists_sec x
      change (0 : R.Sec U) p i • s p i = _
      rw [eq, zero_smul]; rfl
    smul_add x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ A.sheets A.sheets x y z
      rw [sa, eq, eq, eq, sa, smul_add]
    add_smul x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ R.sheets A.sheets x y z
      rw [ra, eq, eq, eq, sa, add_smul] }, ⟨hm⟩, eq⟩

namespace RingSh

/-- A comparison identifies a concrete ring sheaf with a Mathlib ring sheaf on the
same site. Allows for propositionally equal topologies (such as for the usual site
on a space). -/
structure Realization (R : RingSh S) (R' : Sheaf J RingCat) where
  topology_eq : S.topology = J
  app (U : S.Obj) : R'.obj.obj (op U) ≃+* R.Sec U
  naturality {U V : S.Obj} (f : V ⟶ U) (r : R'.obj.obj (op U)) :
    app V (R'.obj.map f.op r) = (app U r).res f

namespace Realization

section Helpers

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat}
  {M N : SheafOfModules.{u} R}

def homMk (f : ∀ U, M.val.obj (op U) →+ N.val.obj (op U))
    (nat : ∀ ⦃U V : C⦄ (i : V ⟶ U) x,
      f V (M.val.restrictₛₗ i.op x) = N.val.restrictₛₗ i.op (f U x))
    (smul : ∀ U (r : R.obj.obj (op U)) x, f U (r • x) = r • f U x) : M ⟶ N :=
  ⟨PresheafOfModules.homMk {
    app U := AddCommGrpCat.ofHom (f U.unop)
    naturality _ _ i := ConcreteCategory.hom_ext _ _ (nat i.unop)
  } (fun U => smul U.unop)⟩

lemma isIso_iff_bijective (f : M ⟶ N) :
    IsIso f ↔ ∀ U, Function.Bijective (f.val.app (op U)) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.forget R),
      ← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf R.obj),
      NatTrans.isIso_iff_isIso_app]
  simp only [ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun h U => h (op U), fun h U => h U.unop⟩

def isoMk (f : ∀ U, M.val.obj (op U) ≃+ N.val.obj (op U))
    (nat : ∀ ⦃U V : C⦄ (i : V ⟶ U) x,
      f V (M.val.restrictₛₗ i.op x) = N.val.restrictₛₗ i.op (f U x))
    (smul : ∀ U (r : R.obj.obj (op U)) x, f U (r • x) = r • f U x) : M ≅ N :=
  let g : M ⟶ N := homMk (fun U => (f U).toAddMonoidHom) nat smul
  have : IsIso g := (isIso_iff_bijective g).mpr (fun U => (f U).bijective)
  asIso g

end Helpers

variable {R : RingSh S} {R' : Sheaf J RingCat}
variable (e : Realization R R')

lemma naturality_symm {U V : S.Obj} (f : V ⟶ U) (r : R.Sec U) :
    (e.app V).symm (r.res f) = R'.obj.map f.op ((e.app U).symm r) := by
  apply (e.app V).injective
  rw [RingEquiv.apply_symm_apply, naturality, RingEquiv.apply_symm_apply]

open scoped ToposInterop

scoped instance (R : RingSh S) : Category (ModSh R) where
  Hom := ModSh.Hom
  id := ModSh.Hom.id
  comp f g := g.comp f
  id_comp := ModSh.Hom.comp_id
  comp_id := ModSh.Hom.id_comp
  assoc _ _ _ := (ModSh.Hom.comp_assoc ..).symm

@[implicit_reducible]
def modObj (M : ModSh.{_, _, w} R) : SheafOfModules.{max u w} R' :=
  let inst (U : S.Objᵒᵖ) : Module (R'.obj.obj U) (M.toAbSh.presheaf.obj U) :=
    Module.compHom (M.Sec U.unop) (e.app U.unop).toRingHom
  ⟨PresheafOfModules.ofPresheaf M.toAbSh.presheaf (by
    intro U V i r m
    change M.Sec U.unop at m
    change (e.app U.unop r • m).res i.unop = e.app V.unop (R'.obj.map i.unop.op r) • m.res i.unop
    rw [e.naturality i.unop]
    rfl), (M.toAbSh.toSheaf e.topology_eq).property⟩

@[implicit_reducible]
def modFunctor : ModSh.{_, _, w} R ⥤ SheafOfModules.{max u w} R' where
  obj := e.modObj
  map f := homMk
    (fun U => (ModSh.Hom.sec f U).toAddMonoidHom)
    (fun _ _ _ _ => rfl)
    (fun U r x => (ModSh.Hom.sec f U).map_smul (e.app U r) x)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : e.modFunctor.Faithful where
  map_injective {M N f g} h := by
    refine ModSh.Hom.ext <| funext fun p => LinearMap.ext fun x => ?_
    obtain ⟨U, i, s, rfl⟩ := M.sheets.exists_sec x
    exact congrArg (fun a : e.modObj M ⟶ e.modObj N =>
      (show N.Sec U from a.val.app (op U) s) p i) h

instance : e.modFunctor.Full where
  map_surjective {M N} g := by
    obtain ⟨f, hf⟩ := AbSh.Hom.bijective_onPresheaf
      (A := M.toAbSh) (B := N.toAbSh) |>.surjective
      ((PresheafOfModules.toPresheaf _).map g.val)
    have hg (U : S.Obj) (s : M.Sec U) p i :
        (show N.Sec U from g.val.app (op U) s) p i = f.app p (s p i) :=
      congrArg (fun a : M.toAbSh.presheaf ⟶ N.toAbSh.presheaf =>
        (a.app (op U) s).app p i) hf.symm
    have smul (p : S.pt) (r : R p) (x : M p) :
        (f.app p (r • x) : N p) = r • (f.app p x : N p) := by
      obtain ⟨U, i, t, s, rfl, rfl⟩ := R.sheets.exists_sec₂ M.sheets r x
      obtain ⟨r, rfl⟩ := (e.app U).surjective t
      change (f.app p ((e.app U r • s) p i) : N p) = _
      rw [← hg, ← hg]
      exact congrArg (fun s : N.Sec U => s p i) ((g.val.app (op U)).hom.map_smul r s)
    let f' : M.Hom N := ⟨fun p => { f.app p with map_smul' := smul p }, f.map⟩
    exact ⟨f', SheafOfModules.hom_ext ((PresheafOfModules.toPresheaf _).map_injective hf)⟩

private lemma mem_modEssImage (M : SheafOfModules.{max u w} R') (A : AbSh.{u, w} S)
    (d : ∀ U, A.Sec U ≃+ M.val.obj (op U))
    (hd : ∀ ⦃U V : S.Obj⦄ (i : V ⟶ U) x, d V (x.res i) = M.val.restrictₛₗ i.op (d U x)) :
    (e.modFunctor : ModSh.{_, _, w} R ⥤ _).essImage M := by
  let inst (U : S.Obj) : Module (R.Sec U) (A.Sec U) :=
    letI := Module.compHom (M.val.obj (op U)) (e.app U).symm.toRingHom
    (d U).module _
  have act (U : S.Obj) (r : R.Sec U) (x : A.Sec U) :
      d U (r • x) = (e.app U).symm r • d U x := (d U).apply_symm_apply _
  obtain ⟨mod, smul, eq⟩ := A.exists_module R (by
    intro U V i r x
    apply (d V).injective
    rw [hd, act, LinearMap.map_smulₛₗ, act, hd, e.naturality_symm]
    )
  let N : ModSh R := {
    stalk p := A.stalk p
    sheets := A.sheets
    good_zero := A.sheets.good_zero _
    good_add := Sheets.Good.add
    good_neg := Sheets.Good.neg
    good_smul := Sheets.Good.smul }
  refine ⟨N, ⟨isoMk d hd ?_⟩⟩
  intro U r x
  change A.Sec U at x
  exact (congrArg (d U) (Sheets.Hom.ext
    (funext fun p => funext fun i => eq U (e.app U r) x p i))).trans
    ((act U _ x).trans (by rw [RingEquiv.symm_apply_apply]; rfl))

instance : (e.modFunctor : ModSh.{_, _, max u w} R ⥤ _).EssSurj where
  mem_essImage M := by
    obtain ⟨A, ⟨d⟩⟩ := Functor.EssSurj.mem_essImage (Site.abFunctor.{u, max u w} S e.topology_eq)
      ((SheafOfModules.toSheaf _).obj M)
    let d' := (sheafToPresheaf _ _).mapIso d
    exact e.mem_modEssImage M A
      (fun U => (d'.app (op U)).addCommGroupIsoToAddEquiv)
      (fun _ _ i x => CategoryTheory.congr_fun (d'.hom.naturality i.op) x)

instance : (e.modFunctor : ModSh.{_, _, max u w} R ⥤ _).IsEquivalence := { }

@[implicit_reducible]
def modEquivalence : ModSh.{_, _, max u w} R ≌ SheafOfModules.{max u w} R' :=
  e.modFunctor.asEquivalence

variable {R : RingSh.{u, v} S} {R' : Sheaf J RingCat.{max u v}}
variable (e : Realization R R')

def unitIso : e.modFunctor.obj R.self ≅ SheafOfModules.unit R' :=
  (isoMk (fun U => (e.app U).toAddEquiv)
    (fun _ _ i x => e.naturality i x) (fun U r x => map_mul (e.app U) r x)).symm

end Realization

end RingSh

/-! ## Isomorphisms -/

open scoped RingSh.Realization

namespace ModSh

variable {R : RingSh S} {M N : ModSh.{_, _, v} R}

abbrev Hom.asArrow (f : M.Hom N) : M ⟶ N := f

def Equiv.toIso (e : M.Equiv N) : M ≅ N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := Hom.ext (funext fun p => LinearMap.ext ((e p).symm_apply_apply))
  inv_hom_id := Hom.ext (funext fun p => LinearMap.ext ((e p).apply_symm_apply))

lemma isIso_iff_bijective (f : M.Hom N) :
    IsIso f.asArrow ↔ ∀ p, Function.Bijective (f p) := by
  constructor
  · intro _ p
    let g := Hom.stalk (inv f.asArrow) p
    have left : Function.LeftInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.hom_inv_id f.asArrow)
    have right : Function.RightInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.inv_hom_id f.asArrow)
    exact ⟨left.injective, right.surjective⟩
  · intro h
    exact (Equiv.ofBijective f h).toIso.isIso_hom

end ModSh

namespace RingSh.Realization

variable {R : RingSh S} {R' : Sheaf J RingCat} (e : Realization R R')
variable {M N : ModSh.{_, _, w} R}

/-- The sections are unchanged; scalar action transported. -/
def modSec (M : ModSh.{_, _, w} R) (U : S.Obj) :
    (e.modFunctor.obj M).val.obj (op U) ≃+ M.Sec U :=
  AddEquiv.refl _

end RingSh.Realization

end OAI.NumberTheory.Transcendence
