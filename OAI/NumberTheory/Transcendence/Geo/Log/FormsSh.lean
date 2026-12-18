module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import OAI.NumberTheory.Transcendence.Geo.Log.Diff
public import OAI.NumberTheory.Transcendence.Geo.Log.PrelogSh
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
import OAI.NumberTheory.Transcendence.Deep.CDGA.Eps
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Defs
import OAI.NumberTheory.Transcendence.Deep.CDGASh.Coalgebra
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Exterior

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Log.DiffSh

/-!
# Presentations for sheaves of differential forms

`DiffSh P` places a `Diff` (a type of differential forms) at each stalk
with openness of relation predicates. Compatibility of maps (`Allows`)
is checked stalkwise.

For the resulting sheaf of de Rham complexes see `FormsSh`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {A : RingSh X}

@[ext]
structure DiffSh (P : PrelogSh A) where
  stalk (p : X.pt) : Diff (P.stalk p)
  open_const : A.sheets.Open (fun p => (stalk p).const)
  open_logConst : P.sheets.Open (fun p => (stalk p).logConst)
  chain_repr {p n u x du} : (stalk p).chain n u x du →
    ∃ (U : X.Obj) (y : X.ptOver U p) (s : A.Fam U) (t ds : Fin n → A.Fam U),
      A.Good s ∧ (∀ i, A.Good (t i)) ∧ (∀ i, A.Good (ds i)) ∧
      s p y = u ∧ (∀ i, t i p y = x i) ∧ (∀ i, ds i p y = du i) ∧
      ∀ q z, (stalk q).chain n (s q z) (fun i => t i q z) (fun i => ds i q z)

namespace DiffSh

variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

def Allows (D : DiffSh P) (E : DiffSh Q) (φ : P.Map Q a) : Prop :=
  ∀ p, (D.stalk (f p)).Allows (E.stalk p) (φ.stalk p)

/-! ## Basic presentations -/

@[implicit_reducible]
def constants (P : PrelogSh A) (c : ∀ p, A p → Prop) (l : ∀ p, P.M p → Prop)
    (hc : A.sheets.Open c) (hl : P.sheets.Open l) : DiffSh P where
  stalk p := Diff.constants _ (c p) (l p)
  open_const := hc
  open_logConst := hl
  chain_repr h := False.elim h

@[implicit_reducible]
def abs (P : PrelogSh A) : DiffSh P :=
  constants P _ _ (Sheets.open_false _) (Sheets.open_false _)

@[implicit_reducible]
def overRing (Q : PrelogSh B) (a : RingSh.Map f A B) : DiffSh Q :=
  constants Q (fun p => (· ∈ Set.range (a p))) _ a.good.open_range (Sheets.open_false _)

@[implicit_reducible]
def rel (φ : P.Map Q a) : DiffSh Q :=
  constants Q _ _ a.good.open_range φ.good.open_range

lemma rel_stalk (p : Y.pt) : (rel φ).stalk p = Diff.rel (φ.stalk p) := rfl

variable {K : Type*} [CommRing K]

/-! ## Constants and relative maps -/

def IsConst (D : DiffSh P) (s : A.Raw) : Prop := ∀ p, (D.stalk p).dx (s p) = 0

def IsLogConst (D : DiffSh P) (s : P.Raw) : Prop := ∀ p, (D.stalk p).dlog (s p) = 0

lemma rel_const (φ : P.Map Q a) (s : A.Raw) : (rel φ).IsConst (a.rawMap s) :=
  fun p => Diff.rel_dx (φ.stalk p) (s (f p))

lemma rel_logConst (φ : P.Map Q a) (s : P.Raw) : (rel φ).IsLogConst (φ.rawMap s) :=
  fun p => Diff.rel_dlog (φ.stalk p) (s (f p))

lemma allows_rel (dx : ∀ s, F.IsConst (b.rawMap (a.rawMap s)))
    (dlog : ∀ s, F.IsLogConst (ψ.rawMap (φ.rawMap s))) :
    (rel φ).Allows F ψ := by
  classical
  intro p
  rw [rel_stalk]
  apply Diff.allows_rel
  · intro x
    have t := dx (Function.update 0 (f (g p)) x) p
    rwa [RingSh.Map.rawMap_apply, RingSh.Map.rawMap_apply, Function.update_self] at t
  · intro x
    have t := dlog (Function.update 1 (f (g p)) x) p
    rwa [PrelogSh.Map.rawMap_apply, PrelogSh.Map.rawMap_apply, Function.update_self] at t

end DiffSh

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Log.Forms

/-!
# De Rham complex

For `D : Diff P` this constructs the differential on the exterior algebra of
`D.Omega` extending `D.dx` and killing `D.dlog`.

* `D.cdga : CDGA`
* Total ring `D.Forms`; generators `D.of`, `D.Dx`, `D.Dlog`.
* Degree 0 and 1 generators `D.base`, `D.dx₁`, `D.dlog₁`.
* Functoriality: `Allows.map`.
* Universal property maps to other CDGAs: `IsMap.lift`, `hom_ext`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff
open GA

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

/-! ## Building the differential -/

public abbrev rawGA := Exterior A D.Omega

private def delta : A →+ D.rawGA.Piece 1 :=
  (Exterior.gen _ _).toLinearMap.toAddMonoidHom.comp D.dx

private def tau (x : P.M) : D.rawGA.Piece 1 := Exterior.gen _ _ (D.dlog x)

private lemma deriv0 : D.IsDeriv (Exterior.base A D.Omega).toRingHom D.delta D.tau :=
  D.isDeriv.map (Exterior.genSL _ _)

private def jet : Jet A D.rawGA where
  base := (Exterior.base _ _).toRingHom
  δ := D.delta
  δ_mul := D.deriv0.mul

private lemma deriv_push : D.IsDeriv D.jet.push
    (fun x => Jet.up _ (D.delta x)) (fun x => Jet.up _ (D.tau x)) where
  add _ _ := by rw [map_add, map_add]
  mul := D.jet.push_mul
  log_mul _ _ := by rw [D.deriv0.log_mul, map_add]
  α x := D.jet.push_log (D.deriv0.α x)
  const h := by rw [D.deriv0.const h, map_zero]
  logConst h := by rw [D.deriv0.logConst h, map_zero]
  chain h := by
    obtain ⟨g, e, t⟩ := D.dd h
    exact D.jet.push_chain (D.deriv0.chain h) g e (fun i => D.deriv0.chain (t i))

private def theta : Hom D.rawGA D.rawGA.jet := Exterior.lift _ D.deriv_push.lift

private lemma theta_of (x) :
    D.theta.f (algebraMap A _ x) = D.jet.push x :=
  Exterior.lift_algebraMap ..

private lemma theta_dx (x) :
    D.theta.f (D.delta x) = Jet.up _ (D.delta x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dx x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dx x))

private lemma theta_tau (x) :
    D.theta.f (D.tau x) = Jet.up _ (D.tau x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dlog x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dlog x))

@[elab_as_elim]
private lemma raw_induction {p : D.rawGA → Prop} (w : D.rawGA)
    (of : ∀ x, p (algebraMap A _ x)) (Dx : ∀ x, p (D.delta x)) (Dlog : ∀ x, p (D.tau x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w := by
  refine Exterior.induction w of ?_ mul add
  intro m
  refine omega_induction m Dx Dlog ?_ ?_
  · intro _ _ h k; rw [map_add]; exact add _ _ h k
  · intro _ _ h; rw [map_smul, Algebra.smul_def]; exact mul _ _ (of _) h

private lemma jet_sec (w : D.rawGA) : Eps.re (D.theta.f w) = w := by
  induction w using D.raw_induction with
  | of x => rw [theta_of]; rfl
  | Dx x => rw [theta_dx]; rfl
  | Dlog x => rw [theta_tau]; rfl
  | mul _ _ h k => rw [map_mul, Eps.re_mul, h, k]
  | add _ _ h k => rw [map_add, Eps.re_add, h, k]

public def wkD : D.rawGA →+ D.rawGA := D.theta.jetD

public lemma wkD_isD : D.rawGA.IsD D.wkD :=
  D.theta.jetD_isD D.jet_sec

private lemma wkD_of (x) : D.wkD (algebraMap A _ x) = D.delta x :=
  congrArg Eps.im (D.theta_of x)

private lemma wkD_Dx (x) : D.wkD (D.delta x) = 0 :=
  congrArg Eps.im (D.theta_dx x)

private lemma wkD_Dlog (x) : D.wkD (D.tau x) = 0 :=
  congrArg Eps.im (D.theta_tau x)

public lemma wkD_sq (w : D.rawGA) : D.wkD (D.wkD w) = 0 := by
  induction w using D.raw_induction with
  | of x => rw [wkD_of, wkD_Dx]
  | Dx x => rw [wkD_Dx, map_zero]
  | Dlog x => rw [wkD_Dlog, map_zero]
  | mul _ _ h k => rw [D.wkD_isD.d_d_mul, h, k, zero_mul, mul_zero, add_zero]
  | add _ _ h k => rw [map_add, map_add, h, k, add_zero]

@[expose] public section

/-- De Rham algebra. -/
@[implicit_reducible] def cdga := D.wkD_isD.cdga D.wkD_sq

instance : Algebra A D.cdga := inferInstanceAs (Algebra A D.rawGA)
instance {i} : Module A (D.cdga.Piece i) := inferInstanceAs (Module A (D.rawGA.Piece i))
abbrev Forms := D.cdga.carrier

def of : A →+* D.Forms := algebraMap A _

def ι : D.Omega →ₗ[A] D.Forms := Exterior.ι A

def Dx : A →+ D.Forms := D.ι.toAddMonoidHom.comp D.dx

def Dlog (x : P.M) : D.Forms := D.ι (D.dlog x)

def base : A ≃+* D.cdga.deg0 := Exterior.base _ _

def gen : D.Omega ≃ₗ[A] D.cdga.Piece 1 := Exterior.gen _ _

def dx₁ : A →+ D.cdga.Piece 1 := D.gen.toLinearMap.toAddMonoidHom.comp D.dx

def dlog₁ (x : P.M) : D.cdga.Piece 1 := D.gen (D.dlog x)

@[simp] lemma ι_dx (x) : D.ι (D.dx x) = D.Dx x := rfl
@[simp] lemma ι_dlog (x) : D.ι (D.dlog x) = D.Dlog x := rfl

lemma smul_def (x : A) (w : D.Forms) : x • w = D.of x * w := Algebra.smul_def x w

lemma ι_injective : Function.Injective D.ι := Exterior.ι_injective ..

lemma isDeriv₁ : D.IsDeriv D.base.toRingHom D.dx₁ D.dlog₁ :=
  D.isDeriv.map (Exterior.genSL _ _)

lemma Dlog_mul (x y) : D.Dlog (x * y) = D.Dlog x + D.Dlog y :=
  congrArg Piece.val (D.isDeriv₁.log_mul x y)

lemma Dx_α (x) : D.Dx (P.α x) = D.of (P.α x) * D.Dlog x :=
  congrArg Piece.val (D.isDeriv₁.α x)

@[elab_as_elim]
lemma forms_induction {p : D.Forms → Prop} (w : D.Forms)
    (of : ∀ x, p (D.of x)) (Dx : ∀ x, p (D.Dx x)) (Dlog : ∀ x, p (D.Dlog x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w :=
  D.raw_induction w of Dx Dlog mul add

lemma ga_ext {T : GA} {φ ψ : Hom D.cdga T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (Dx : ∀ x, φ.f (D.Dx x) = ψ.f (D.Dx x))
    (Dlog : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  Hom.ext fun w => D.forms_induction w of Dx Dlog
    (by intros; rw [map_mul, map_mul]; congr 1)
    (by intros; rw [map_add, map_add]; congr 1)

namespace IsDeriv

variable {D} {T : GA} {f : A →+* T.deg0} {δ : A → T.Piece 1} {τ : P.M → T.Piece 1}

/-- Extend to a graded algebra map. -/
def gaLift (h : D.IsDeriv f δ τ) : Hom D.cdga T := Exterior.lift f h.lift

@[simp] lemma gaLift_of (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.of x) = f x :=
  Exterior.lift_algebraMap ..

@[simp] lemma gaLift_ι (h : D.IsDeriv f δ τ) (w) :
    h.gaLift.f (D.ι w) = h.lift w :=
  Exterior.lift_ι ..

@[simp] lemma gaLift_Dx (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dx x) = δ x := by
  rw [← ι_dx, gaLift_ι, lift_dx]

@[simp] lemma gaLift_Dlog (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dlog x) = τ x := by
  rw [← ι_dlog, gaLift_ι, lift_dlog]

end IsDeriv

@[simp] lemma d_of (x) : D.cdga.d (D.of x) = D.Dx x := D.wkD_of x
@[simp] lemma d_Dx (x) : D.cdga.d (D.Dx x) = 0 := D.wkD_Dx x
@[simp] lemma d_Dlog (x) : D.cdga.d (D.Dlog x) = 0 := D.wkD_Dlog x

@[simp] lemma of_mem (x) : D.of x ∈ D.cdga.deg 0 := (D.base x).property
@[simp] lemma Dlog_mem (x) : D.Dlog x ∈ D.cdga.deg 1 := (D.dlog₁ x).property

@[simp] lemma Dx_eq_zero (x) : D.Dx x = 0 ↔ D.dx x = 0 := map_eq_zero_iff _ D.ι_injective
@[simp] lemma Dlog_eq_zero (x) : D.Dlog x = 0 ↔ D.dlog x = 0 := map_eq_zero_iff _ D.ι_injective

lemma Dx_chain {n u x du} (h : D.chain n u x du) :
    D.Dx u = ∑ i, D.of (du i) * D.Dx (x i) := by
  rw [← ι_dx, D.dx_chain h, map_sum]
  simp only [map_smul, D.smul_def, ι_dx]

/-! ## Universal property -/

variable {T : CDGA}

lemma hom_ext {φ ψ : D.cdga.Hom T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (log : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  CDGA.Hom.toGA_injective (D.ga_ext of (by
    intro x
    rw [← d_of, φ.map_d, ψ.map_d, of]) log)

lemma map_d_of_gaHom (φ : Hom D.cdga T)
    (of : ∀ x, φ.f (D.Dx x) = T.d (φ.f (D.of x)))
    (log : ∀ x, T.d (φ.f (D.Dlog x)) = 0)
    (w : D.Forms) : φ.f (D.cdga.d w) = T.d (φ.f w) := by
  induction w using D.forms_induction with
  | of x => rw [d_of, of]
  | Dx x => rw [d_Dx, of, CDGA.d_d, map_zero]
  | Dlog x => rw [d_Dlog, map_zero, log]
  | mul _ _ h k =>
    rw [CDGA.d_mul, map_add, map_mul, map_mul, φ.map_sign, h, k, map_mul, CDGA.d_mul]
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]

/-- Data defining a CDGA morphism. -/
structure IsMap (T : CDGA) (f : A →+* T) (τ : P.M → T) : Prop where
  mem x : f x ∈ T.deg 0
  log_mem x : τ x ∈ T.deg 1
  closed x : T.d (τ x) = 0
  log_mul (x y) : τ (x*y) = τ x + τ y
  α x : T.d (f (P.α x)) = f (P.α x) * τ x
  const {x} : D.const x → T.d (f x) = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → T.d (f u) = ∑ i, f (du i) * T.d (f (x i))

namespace IsMap

variable {D} {f : A →+* T} {τ : P.M → T}

lemma isDeriv (h : D.IsMap T f τ) :
    D.IsDeriv (T.toDeg0 f h.mem) (fun x => (⟨_, T.d_mem (h.mem x)⟩ : T.Piece 1))
      (fun x => ⟨_, h.log_mem x⟩) where
  add x y := Piece.ext (show T.d (f (x+y)) = _ by rw [map_add, map_add]; rfl)
  mul x y := by
    apply Piece.ext
    show T.d (f (x*y)) = f x * T.d (f y) + f y * T.d (f x)
    rw [map_mul, T.d_mul, T.sign_deg_zero (h.mem _), add_comm, T.comm_deg_zero (h.mem y)]
  log_mul _ _ := Piece.ext (h.log_mul ..)
  α _ := Piece.ext (h.α _)
  const c := Piece.ext (h.const c)
  logConst c := Piece.ext (h.logConst c)
  chain c := by apply Piece.ext; rw [Piece.val_sum]; exact h.chain c

/-- CDGA map by universal property. -/
def lift (h : D.IsMap T f τ) : D.cdga.Hom T where
  toGA := h.isDeriv.gaLift
  map_d := D.map_d_of_gaHom _ (fun x => by
      rw [IsDeriv.gaLift_Dx, IsDeriv.gaLift_of]
      rfl)
    (fun x => by rw [IsDeriv.gaLift_Dlog]; exact h.closed x)

@[simp] lemma lift_of (h : D.IsMap T f τ) (x) : h.lift.f (D.of x) = f x :=
  h.isDeriv.gaLift_of x

@[simp] lemma lift_Dlog (h : D.IsMap T f τ) (x) : h.lift.f (D.Dlog x) = τ x :=
  h.isDeriv.gaLift_Dlog x

end IsMap

/-! ## Functoriality -/

variable {D} {B C : Type*} [CommRing B] [CommRing C]
variable {Q : Prelog B} {R : Prelog C} {E : Diff Q} {F : Diff R}
variable {f : A →+* B} {g : B →+* C} {φ : P.Hom Q f} {ψ : Q.Hom R g}

/-- Graded-algebra map given a semilinear map on 1-forms. -/
def gaMap (l : D.Omega →ₛₗ[f] E.Omega) : Hom D.cdga E.cdga := Exterior.map l

@[simp] lemma gaMap_of (l : D.Omega →ₛₗ[f] E.Omega) (x) :
    (gaMap l).f (D.of x) = E.of (f x) :=
  Exterior.map_algebraMap l x

@[simp] lemma gaMap_ι (l : D.Omega →ₛₗ[f] E.Omega) (w) :
    (gaMap l).f (D.ι w) = E.ι (l w) :=
  Exterior.map_ι l w

namespace Allows

def map (h : D.Allows E φ) : D.cdga.Hom E.cdga where
  toGA := gaMap h.omegaMap
  map_d := D.map_d_of_gaHom _
    (by intro; rw [gaMap_of, d_of, ← ι_dx, gaMap_ι, omegaMap_dx, ι_dx])
    (by intro; rw [← ι_dlog, gaMap_ι, omegaMap_dlog, ι_dlog, d_Dlog])

@[simp] lemma map_of (h : D.Allows E φ) (x) : h.map.f (D.of x) = E.of (f x) :=
  gaMap_of h.omegaMap x

@[simp] lemma map_ι (h : D.Allows E φ) (w) : h.map.f (D.ι w) = E.ι (h.omegaMap w) :=
  gaMap_ι h.omegaMap w

@[simp] lemma map_Dlog (h : D.Allows E φ) (x) :
    h.map.f (D.Dlog x) = E.Dlog (φ.map x) := by
  rw [← ι_dlog, map_ι, omegaMap_dlog, ι_dlog]

end Allows

end

end OAI.NumberTheory.Transcendence.Diff
end

end

/-!
# Sheaf of differential forms

For `D : DiffSh P`, `D.cdga` has stalks the corresponding de Rham CDGAs.
The sheets are constructed here by the coalgebra method (the universal
property lifts the necessary coaction from generators). The characterization
is regularity of the generators. We give a universal property to map to
other CDGA sheaves; in particular we get functoriality via `Allows`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X}
variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

/-! ## Construction via coalgebras -/

open Site (G)

variable (D)

public abbrev stalkCDGA (p : X.pt) := (D.stalk p).cdga

private abbrev stalkForms (p : X.pt) := (D.stalk p).Forms

private def u (p) : A p →+* G D.stalkForms p :=
  (G.mapRingHom fun q => (D.stalk q).of).comp {
    __ := A.sheets.coactAddHom p
    map_one' := A.sheets.global_one.coact p
    map_mul' := (Sheets.HasMul.mul (a := A.sheets)).coact p }

private lemma u_apply (p) (x : A p) :
    D.u p x = G.map (fun q => (D.stalk q).of) (A.sheets.coact p x) := rfl

private lemma d_u (p) (x : A p) :
    (G.cdga D.stalkCDGA p).d (D.u p x) =
      G.map (fun q => (D.stalk q).Dx) (A.sheets.coact p x) := by
  rw [u_apply, G.cdga_d, G.map_map]
  change G.map (fun q y => (D.stalk q).cdga.d ((D.stalk q).of y)) _ = _
  simp

private lemma germ_sum {p : X.pt} {U : X.Obj} {I : Type*} [Fintype I]
    (w : I → X.Fam D.stalkForms U) (y : X.ptOver U p) :
    (∑ i, G.germ (w i) y) = G.germ (fun q z => ∑ i, w i q z) y := by
  refine (map_sum (G.germAddHom y) w Finset.univ).symm.trans ?_
  exact G.germ_congr (fun _ _ => by simp)

private lemma map_eq_zero {L : X.pt → Type*} {S : ∀ q, L q → Prop} {p} {x : G L p}
    (hx : G.Pred S x) (f : ∀ q, L q → D.stalkForms q)
    (hf : ∀ q y, S q y → f q y = 0) :
    G.map f x = 0 := by
  induction x, hx using G.Pred.inductionOn with
  | of_germ _ _ y h =>
    rw [G.map_germ, ← G.germ_zero y]
    exact G.germ_congr fun q z => hf q _ (h q z)

private lemma coalgebra_map (p) :
    (D.stalk p).IsMap (G.cdga D.stalkCDGA p) (D.u p)
      (fun x => G.map (fun q => (D.stalk q).Dlog) (P.sheets.coact p x)) where
  mem x :=
    (G.pred_true (A.sheets.coact p x)).map (fun q _ _ => (D.stalk q).of_mem _)
  log_mem x :=
    (G.pred_true (P.sheets.coact p x)).map (fun q _ _ => (D.stalk q).Dlog_mem _)
  closed x := by
    rw [G.cdga_d, G.map_map]
    exact D.map_eq_zero (G.pred_true _) _ (fun q _ _ => (D.stalk q).d_Dlog _)
  log_mul x y := by
    rw [P.hasMul.mul.coact]
    induction P.sheets.coact p x, P.sheets.coact p y using G.inductionOn₂
    rw [G.map₂_germ, G.map_germ, G.map_germ, G.map_germ, ← G.germ_add]
    exact G.germ_congr (fun q _ => (D.stalk q).Dlog_mul ..)
  α x := by
    rw [d_u, u_apply, P.good.coact]
    induction P.sheets.coact p x using G.inductionOn
    rw [G.map_germ, G.map_germ, G.map_germ, G.map_germ, ← G.germ_mul]
    exact G.germ_congr (fun q _ => (D.stalk q).Dx_α _)
  const h := by
    rw [d_u]
    exact D.map_eq_zero (D.open_const.coact h) _
      (fun q _ c => ((D.stalk q).Dx_eq_zero _).mpr ((D.stalk q).dx_const c))
  logConst h := D.map_eq_zero (D.open_logConst.coact h) _
    (fun q _ c => ((D.stalk q).Dlog_eq_zero _).mpr ((D.stalk q).dlog_const c))
  chain {n u x du} h := by
    obtain ⟨_,y,s,t,ds,hs,ht,hd,rfl,e₁,e₂,ch⟩ := D.chain_repr h
    rw [← funext e₁, ← funext e₂]
    rw [d_u, A.sheets.coact_good hs, G.map_germ]
    refine (G.germ_congr (fun q z => (D.stalk q).Dx_chain (ch q z))).trans ?_
    refine (D.germ_sum (fun i q z => (D.stalk q).of (ds i q z) *
        (D.stalk q).Dx (t i q z)) y).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => by
      rw [d_u, u_apply, A.sheets.coact_good (ht i), A.sheets.coact_good (hd i),
        G.map_germ, G.map_germ, ← G.germ_mul]

private def coaction (p) : (D.stalkCDGA p).Hom (G.cdga D.stalkCDGA p) :=
  (D.coalgebra_map p).lift

private abbrev coactionFn (p) : D.stalkForms p → G D.stalkForms p :=
  (D.coaction p).f

private lemma coaction_of (p) (x) :
    D.coactionFn p ((D.stalk p).of x) =
      G.map (fun q => (D.stalk q).of) (A.sheets.coact p x) :=
  (D.coalgebra_map p).lift_of x

private lemma coaction_Dlog (p) (x) :
    D.coactionFn p ((D.stalk p).Dlog x) =
      G.map (fun q => (D.stalk q).Dlog) (P.sheets.coact p x) :=
  (D.coalgebra_map p).lift_Dlog x

section

variable {L : X.pt → Type*} (a : Sheets L) (i : ∀ p, L p → D.stalkForms p)
variable (hi : ∀ p x, D.coactionFn p (i p x) = G.map i (a.coact p x))

include hi

private lemma counit (p x) : G.extract (D.coactionFn p (i p x)) = i p x := by
  rw [hi, G.extract_map, a.isCoaction_coact.counit]

private lemma coassoc (p x) :
    G.dup (D.coactionFn p (i p x)) = G.map D.coactionFn (D.coactionFn p (i p x)) := by
  rw [hi, G.dup_map, a.isCoaction_coact.coassoc, G.map_map, G.map_map]
  simp only [hi]

end

private lemma isCoaction : G.IsCDGACoaction D.coaction where
  counit p := (D.stalk p).hom_ext
    (D.counit A.sheets (fun q => (D.stalk q).of) D.coaction_of p)
    (D.counit P.sheets (fun q => (D.stalk q).Dlog) D.coaction_Dlog p)
  coassoc p := (D.stalk p).hom_ext
    (D.coassoc A.sheets (fun q => (D.stalk q).of) D.coaction_of p)
    (D.coassoc P.sheets (fun q => (D.stalk q).Dlog) D.coaction_Dlog p)

private def build : CDGASh X := .ofCoalgebra D.coaction D.isCoaction

public def sheets : Sheets (fun p => D.stalkCDGA p) := D.build.sheets

@[expose] public section

/-- Sheaf of de Rham CDGAs. -/
abbrev cdga : CDGASh X where
  stalk p := (D.stalk p).cdga
  sheets := D.sheets
  additive := by exact D.build.additive
  hasMul := by exact D.build.hasMul
  open_deg := by exact D.build.open_deg
  map_sign := by exact D.build.map_sign
  map_d := by exact D.build.map_d

lemma map_of : A.sheets.Map D.cdga.sheets (fun p => (D.stalk p).of) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change ((CDGASh.ofCoalgebra D.coaction D.isCoaction).coact p).f _ = _
  rw [CDGASh.ofCoalgebra_coact]
  exact D.coaction_of p x

instance : D.sheets.HasMul := D.cdga.hasMul

lemma map_Dlog : P.sheets.Map D.cdga.sheets (fun p => (D.stalk p).Dlog) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change ((CDGASh.ofCoalgebra D.coaction D.isCoaction).coact p).f _ = _
  rw [CDGASh.ofCoalgebra_coact]
  exact D.coaction_Dlog p x

lemma map_Dx : A.sheets.Map D.cdga.sheets (fun p => (D.stalk p).Dx) := by
  simpa only [Diff.d_of] using D.cdga.map_d.comp D.map_of

/-! ## Universal property -/

lemma map_of_generators {T : CDGASh Y}
    (u : ∀ p, (D.cdga.stalk (f p)).Hom (T.stalk p))
    (of : (f.pullSheets A.sheets).Map T.sheets
      (fun p x => (u p).f ((D.stalk (f p)).of x)))
    (log : (f.pullSheets P.sheets).Map T.sheets
      (fun p x => (u p).f ((D.stalk (f p)).Dlog x))) :
    (f.pullSheets D.cdga.sheets).Map T.sheets (fun p => (u p).f) := by
  rw [CDGASh.map_iff_coact]
  rw [Geom.map_pull_iff_coact] at of log
  intro p
  apply Diff.hom_ext
  · intro x
    change T.sheets.coact p _ = f.gOver (fun q => (u q).f) (D.cdga.sheets.coact (f p) _)
    rw [D.map_of.coact, Geom.gOver_map]
    exact of p x
  · intro x
    change T.sheets.coact p _ = f.gOver (fun q => (u q).f) (D.cdga.sheets.coact (f p) _)
    rw [D.map_Dlog.coact, Geom.gOver_map]
    exact log p x

namespace Allows

variable {D}

def map (h : D.Allows E φ) : CDGASh.Map f D.cdga E.cdga where
  app p := (h p).map
  map := D.map_of_generators _
    (by simpa only [Diff.Allows.map_of] using E.map_of.comp a.good)
    (by simpa only [Diff.Allows.map_Dlog] using E.map_Dlog.comp φ.good)

end Allows

/-! ## Pieces as modules -/

@[implicit_reducible]
def piece (i : ℤ) : ModSh A where
  stalk p := (D.stalk p).cdga.Piece i
  sheets := D.cdga.pieceSheets i
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (D.map_of h).mul (D.cdga.map_piece_val _ k)

lemma map_dx₁ : A.sheets.Map (D.piece 1).sheets (fun p => (D.stalk p).dx₁) :=
  D.map_Dx

lemma map_dlog₁ : P.sheets.Map (D.piece 1).sheets (fun p => (D.stalk p).dlog₁) :=
  D.map_Dlog

@[implicit_reducible]
def omega : ModSh A where
  stalk p := (D.stalk p).Omega
  sheets := (D.piece 1).sheets.induceOpen (fun p => (D.stalk p).gen)
    (fun p => (D.stalk p).gen.injective)
    ((Sheets.open_true _).congr (fun p x => (iff_true_intro ((D.stalk p).gen.surjective x)).symm))
  good_zero := (D.piece 1).good_zero.congr fun p _ => (map_zero (D.stalk p).gen).symm
  good_add h k := ((D.piece 1).good_add h k).congr fun p _ => (map_add (D.stalk p).gen ..).symm
  good_neg h := ((D.piece 1).good_neg h).congr fun p _ => (map_neg (D.stalk p).gen _).symm
  good_smul h k := ((D.piece 1).good_smul h k).congr fun p _ =>
    (map_smul (D.stalk p).gen ..).symm

lemma map_dx : A.sheets.Map D.omega.sheets (fun p => (D.stalk p).dx) :=
  D.map_dx₁

lemma map_dlog : P.sheets.Map D.omega.sheets (fun p => (D.stalk p).dlog) :=
  D.map_dlog₁

lemma map_ι : D.omega.sheets.Map D.cdga.sheets (fun p => (D.stalk p).ι) :=
  fun _ _ h => h

namespace Allows

variable {D}

def omegaMap (h : D.Allows E φ) : ModSh.Map a D.omega E.omega where
  stalk p := (h p).omegaMap
  good := fun _ _ hs =>
    (h.map.map (f.pull_map D.map_ι hs)).congr (fun p _ => (h p).map_ι _)

end Allows

end

end OAI.NumberTheory.Transcendence.DiffSh
