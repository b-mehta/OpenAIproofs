module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Lift
public import OAI.NumberTheory.Transcendence.Geo.Log.Diff
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Localization.Basic
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import OAI.NumberTheory.Transcendence.Geo.Log.Chart
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import Mathlib.RingTheory.LocalRing.Module
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs

section
-- merged from OAI.NumberTheory.Transcendence.Deep.Frob.LiftSquare

/-!
# Factoring log thickenings and changing infinitesimal coordinates

With a finite tuple of log coordinates known, to check that another finite tuple
works it suffices to test square-zero thickenings. Indeed against a general nil-kernel
test object one already has lifts by the first tuple; one just needs to adjust a finite
list of coordinates. The finitely many errors generate a nilpotent ideal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PLRing.Hom

universe w

variable {P Q R : PLRing}

variable {ι κ : Type*} {f : P.Hom Q} {z : ι → Q.Term}

/-! ## Log deformation theory -/

open Module
variable {T S : PLRing}

/-- Logarithmic differential, relative to base. -/
def dTerm (f : P.Hom Q) : Q.Term → (Diff.rel f.log).Omega :=
  Sum.elim (Diff.rel f.log).dx (Diff.rel f.log).dlog

namespace IsThick

variable {i : T.Hom S}
variable (h : i.IsThick) (sq : RingHom.ker i.ring ^ 2 = ⊥)
include sq

private lemma prod_zero (x y : RingHom.ker i.ring) : x.1 * y.1 = 0 :=
  Ideal.mem_bot.mp (sq ▸ by rw [pow_two]; exact Ideal.mul_mem_mul x.2 y.2)

lemma twist_add (x y : RingHom.ker i.ring) :
    h.twist (x + y) = h.twist x * h.twist y := by
  symm
  apply h.twist_ext
  rw [map_mul, α_twist, α_twist, add_mul, one_mul, mul_add, mul_one, prod_zero sq, add_zero]
  simp [add_assoc, add_comm]

variable {a b : Q.Hom T}

private lemma characterization (f : P.Hom Q) (a : Q.Hom T)
    (δ : Q.Term → RingHom.ker i.ring) :
    (∃ b : Q.Hom T, b.comp f = a.comp f ∧
      ∀ x, b.term x = h.shift (a.term x) (δ x)) ↔
    (Diff.rel f.log).IsDeriv a.ring (δ ∘ Sum.inl) (δ ∘ Sum.inr) := by
  let F (x : Q.A) : T.A := a.ring x + δ (.inl x)
  let G (m : Q.M) : T.M := a.map m * h.twist (δ (.inr m))
  have ad (x y : Q.A) : F (x + y) = F x + F y ↔
      δ (.inl (x + y)) = δ (.inl x) + δ (.inl y) := by
    dsimp only [F]
    rw [map_add, add_add_add_comm (a.ring x) ↑(δ (.inl x)),
      add_right_inj, Subtype.ext_iff]
    rfl
  have mul (x y : Q.A) : F (x * y) = F x * F y ↔
      δ (.inl (x * y)) = a.ring x • δ (.inl y) + a.ring y • δ (.inl x) := by
    dsimp only [F]
    rw [map_mul, add_mul, mul_add, mul_add, prod_zero sq, add_zero, add_assoc,
      mul_comm (δ (.inl x)).1, add_right_inj, Subtype.ext_iff]
    rfl
  have logMul (m n : Q.M) : G (m * n) = G m * G n ↔
      δ (.inr (m * n)) = δ (.inr m) + δ (.inr n) := by
    dsimp only [G]
    have := h.cancel
    rw [map_mul, mul_mul_mul_comm, mul_right_inj, ← twist_add h sq, h.twist_injective.eq_iff]
  have al (m : Q.M) : F (Q.α m) = T.α (G m) ↔
      δ (.inl (Q.α m)) = a.ring (Q.α m) • δ (.inr m) := by
    dsimp only [F, G]
    rw [map_mul, a.comm, α_twist, mul_add, mul_one, add_right_inj, Subtype.ext_iff]
    rfl
  constructor
  · rintro ⟨b, hb, hx⟩
    have hf (x : Q.A) : F x = b.ring x := (Sum.inl.inj (hx (.inl x))).symm
    have hg (m : Q.M) : G m = b.map m := (Sum.inr.inj (hx (.inr m))).symm
    have he (x : P.Term) : δ (f.term x) = 0 := by
      apply h.shift_injective (a.term (f.term x))
      rw [← hx, shift_zero]
      exact comp_eq hb x
    exact {
      add x y := (ad x y).mp (by simp [hf])
      mul x y := (mul x y).mp (by simp [hf])
      log_mul m n := (logMul m n).mp (by simp [hg])
      α m := (al m).mp (by rw [hf, hg, b.comm])
      const := by rintro _ ⟨x, rfl⟩; exact he (.inl x)
      logConst := by rintro _ ⟨m, rfl⟩; exact he (.inr m)
      chain := False.elim }
  · intro d
    let b : Q.Hom T := {
      ring := {
        toFun := F
        map_zero' := by dsimp only [F]; simp [show δ (.inl 0) = 0 from d.zero]
        map_one' := by dsimp only [F]; simp [show δ (.inl 1) = 0 from d.one]
        map_add' x y := (ad x y).mpr (d.add x y)
        map_mul' x y := (mul x y).mpr (d.mul x y) }
      log := {
        map := {
          toFun := G
          map_one' := by dsimp only [G]; simp [show δ (.inr 1) = 0 from d.log_one]
          map_mul' m n := (logMul m n).mpr (d.log_mul m n) }
        comm m := ((al m).mpr (d.α m)).symm } }
    have hb (x) : b.term x = h.shift (a.term x) (δ x) := by cases x <;> rfl
    refine ⟨b, ext_term fun x => ?_, hb⟩
    have he : δ (f.term x) = 0 := by
      cases x with
      | inl y => exact d.const ⟨y, rfl⟩
      | inr m => exact d.logConst ⟨m, rfl⟩
    simp [hb, he]

/-- Perturb a lift by a relative vector into a square-zero ideal. -/
lemma perturb (a : Q.Hom T)
    (D : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker i.ring) :
    ∃ b : Q.Hom T, i.comp b = i.comp a ∧ b.comp f = a.comp f ∧
      ∀ x, b.term x = h.shift (a.term x) (D (f.dTerm x)) := by
  obtain ⟨b, e, hb⟩ := (characterization h sq f a (fun x => D (f.dTerm x))).mpr
    ((Diff.rel f.log).isDeriv.map D)
  exact ⟨b, ext_term (by simp [hb]), e, hb⟩

/-- Two lifts differ by a vector. -/
lemma difference (hi : i.comp b = i.comp a) (hf : b.comp f = a.comp f) :
    ∃ D : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker i.ring,
      ∀ x, b.term x = h.shift (a.term x) (D (f.dTerm x)) := by
  choose δ hδ using fun x => h.exists_shift (comp_eq hi x)
  let d := (characterization h sq f a δ).mp ⟨b, hf, hδ⟩
  refine ⟨d.lift, fun x => (hδ x).trans (congrArg (h.shift _) ?_)⟩
  cases x with
  | inl y => exact (d.lift_dx y).symm
  | inr m => exact (d.lift_dlog m).symm

end IsThick

open TrivSqZeroExt

private lemma tangent {Q : PLRing.{w, w}} (hq : IsCancelMul Q.M)
    (M : Type w) [AddCommGroup M] [Module Q.A M] :
    ∃ (T S : PLRing.{w, w}) (g : T.Hom S) (a : Q.Hom T),
      g.IsThick ∧ RingHom.ker g.ring ^ 2 = ⊥ ∧
      letI := Module.compHom (RingHom.ker g.ring) a.ring
      Nonempty (M ≃ₗ[Q.A] RingHom.ker g.ring) := by
  let := Module.compHom M ((RingHom.id Q.A).fromOpposite fun _ _ => mul_comm ..)
  have : IsCentralScalar Q.A M := ⟨fun _ _ => rfl⟩
  let i := inlHom Q.A M
  let p := (fstHom Q.A Q.A M).toRingHom
  let T := (Q.log.push i).assoc.bundle
  let S := (T.log.push p).assoc.bundle
  let a : Q.Hom T := ⟨i, (Q.log.push i).toAssoc.comp (Q.log.pushHom i)⟩
  let g : T.Hom S := ⟨p, (T.log.push p).toAssoc.comp (T.log.pushHom p)⟩
  refine ⟨T, S, g, a, ?_, kerIdeal_sq .., ?_⟩
  · have : IsCancelMul (Q.log.push i).M := hq
    refine ⟨(Q.log.push i).assoc_isLog, (T.log.push p).assoc_isLog,
      inferInstanceAs (IsCancelMul (Q.log.push i).assoc.M),
      .comp (Prelog.toAssoc_strict _) (Prelog.pushHom_strict ..),
      fun x => ⟨i x, rfl⟩, fun x hx => ⟨2, ?_⟩⟩
    change (x : TrivSqZeroExt Q.A M) ^ 2 = 0
    rw [(mem_kerIdeal_iff_inr _ _ _).mp hx, pow_two, inr_mul_inr]
  · let := Module.compHom (RingHom.ker g.ring) a.ring
    refine ⟨{
      toFun m := ⟨inr m, rfl⟩
      invFun x := snd x.val
      left_inv _ := rfl
      right_inv x := Subtype.ext ((mem_kerIdeal_iff_inr _ _ _).mp x.2).symm
      map_add' x y := Subtype.ext (inr_add ..)
      map_smul' r x := Subtype.ext ?_ }⟩
    change inr (r • x) = inl r * inr x
    rw [inl_mul_eq_smul, inr_smul]

lemma IsCoord.maps_bijective {Q : PLRing.{w, w}} {f : P.Hom Q} {z : ι → Q.Term}
    (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M)
    (M : Type w) [AddCommGroup M] [Module Q.A M] :
    Function.Bijective
      (fun D : (Diff.rel f.log).Omega →ₗ[Q.A] M => fun i => D (f.dTerm (z i))) := by
  obtain ⟨T, S, g, a, hg, sq, e⟩ := tangent hq M
  let := Module.compHom (RingHom.ker g.ring) a.ring
  obtain ⟨e⟩ := e
  constructor
  · intro D D' hD
    let d (L : _ →ₗ[Q.A] M) : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker g.ring :=
      let l := e.toLinearMap.comp L
      ⟨⟨l, l.map_add⟩, l.map_smul'⟩
    obtain ⟨b, hb, hb', hb''⟩ := hg.perturb sq a (d D)
    obtain ⟨c, hc, hc', hc''⟩ := hg.perturb sq a (d D')
    have h : b = c := (hz hg).uniq (hb.trans hc.symm) (hb'.trans hc'.symm) (fun i => by
      rw [hb'', hc'']
      exact congrArg _ (congrArg e (congrFun hD i)))
    have he (x) : D (f.dTerm x) = D' (f.dTerm x) :=
      e.injective (hg.shift_injective (a.term x)
        (show hg.shift (a.term x) (d D (f.dTerm x)) = hg.shift _ (d D' (f.dTerm x)) by
          rw [← hb'', ← hc'', h]))
    exact Diff.omega_ext (fun x => he (.inl x)) (fun m => he (.inr m))
  · intro v
    obtain ⟨b, hb, hb', hb''⟩ := (hz hg).lift
      (show g.comp (a.comp f) = (g.comp a).comp f by rfl)
      (fun i => hg.shift (a.term (z i)) (e (v i))) (by simp)
    obtain ⟨d, hd⟩ := hg.difference sq hb hb'
    let l : (Diff.rel f.log).Omega →ₗ[Q.A] RingHom.ker g.ring := ⟨⟨d, d.map_add⟩, d.map_smul'⟩
    refine ⟨e.symm.toLinearMap.comp l, ?_⟩
    funext i
    exact e.symm_apply_eq.mpr
      (hg.shift_injective (a.term (z i)) ((hd _).symm.trans (hb'' i)))

namespace IsCoord

variable {Q : PLRing.{w, w}} {f : P.Hom Q} {ι : Type} {z : ι → Q.Term}
variable (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M)

lemma independent : IsCoord.{w} f z → IsCancelMul Q.M →
    Function.Bijective (Finsupp.linearCombination Q.A (f.dTerm ∘ z)) := by
  intro h k
  let a := Finsupp.linearCombination Q.A (f.dTerm ∘ z)
  obtain ⟨b, hb⟩ := (h.maps_bijective k (ι →₀ Q.A)).2 (fun i => Finsupp.single i 1)
  have b_apply (i) : b (f.dTerm (z i)) = Finsupp.single i 1 := congrFun hb i
  have h₁ : a.comp b = LinearMap.id := (h.maps_bijective k _).1 (by ext i; simp [b_apply, a])
  have h₂ : b.comp a = LinearMap.id := Finsupp.lhom_ext fun i x => by
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, LinearMap.comp_apply, a, Finsupp.linearCombination_single, one_smul,
      Function.comp_apply, b_apply, LinearMap.id_apply]
  exact ⟨Function.LeftInverse.injective (g := b) (LinearMap.congr_fun h₂),
    Function.RightInverse.surjective (g := b) (LinearMap.congr_fun h₁)⟩

/-- A chart yields a basis of log differentials. -/
def basis (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M) :
    Basis ι Q.A (Diff.rel f.log).Omega :=
  Basis.ofRepr (LinearEquiv.ofBijective _ (hz.independent hq)).symm

@[simp]
lemma basis_apply (i : ι) : hz.basis hq i = f.dTerm (z i) := by
  change Finsupp.linearCombination Q.A (f.dTerm ∘ z) (Finsupp.single i 1) = _
  simp

end IsCoord
end OAI.NumberTheory.Transcendence.PLRing.Hom
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Deep.Frob.LiftChart

/-!
# Recognizing log lift coordinates

* Strict base change with the target a localization of the tensor product.
* Strict maps with no coordinates (étale).
* Passing from ring coordinates to log coordinates when the base log structure
  is trivial and a free chart is given on the target.
-/

@[expose] public section
noncomputable section

universe w

namespace RingHom

variable {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*}

/-- Full chart testing against elementwise nil thickenings. -/
structure NilCoord (f : A →+* B) (z : ι → B) : Prop where
  lift {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a : A →+* T} {b : B →+* S} (he : g.comp a = b.comp f)
      (t : ι → T) (ht : ∀ i, g (t i) = b (z i)) :
      ∃ c : B →+* T, g.comp c = b ∧ c.comp f = a ∧ ∀ i, c (z i) = t i
  ext {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a b : B →+* T} (he : g.comp a = g.comp b)
      (h : a.comp f = b.comp f) (hz : ∀ i, a (z i) = b (z i)) :
      a = b

end RingHom

namespace OAI.NumberTheory.Transcendence

open PLRing

/-- Tuple of log elements and ring elements. -/
def PLRing.logTerms (P : PLRing) {ι κ : Type*} (x : ι → P.M) (y : κ → P.A) :
    ι ⊕ κ → P.Term :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ y)

namespace PLRing.Hom

variable {P Q P' Q' : PLRing} {f : P.Hom Q}
variable {ι κ : Type*} {z : ι → Q.Term}

private lemma term_eq_inl {g : P.Hom Q} {t : P.Term} {a : Q.A}
    (e : g.term t = .inl a) : ∃ u, t = .inl u ∧ g.ring u = a := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

private lemma term_eq_inr {g : P.Hom Q} {t : P.Term} {m : Q.M}
    (e : g.term t = .inr m) : ∃ u, t = .inr u ∧ g.map u = m := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

lemma trivial_ext (hp : ∀ m, IsUnit (P.α m)) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) : f = g := by
  refine ext e (MonoidHom.ext fun m => hq.inj ?_ ?_)
  · rw [f.log.comm]
    exact (hp m).map _
  · rw [f.log.comm, g.log.comm, e]

lemma free_ext {x : ι → P.M} (hx : P.log.IsFreeChart x) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) (h : ∀ i, f.map (x i) = g.map (x i)) :
    f = g :=
  ext e (congrArg Prelog.Hom.map (hx.ext hq (φ := f.log.ofEq e) (ψ := g.log) h))
/-- Convert an ordinary chart to a log chart over trivial base,
declaring a subset of the coordinates logarithmic. -/
lemma IsCoord.of_free {x : ι → Q.M} {y : κ → Q.A}
    (hp : ∀ m, IsUnit (P.α m))
    (hx : Q.log.IsFreeChart x)
    (h : RingHom.NilCoord.{w} f.ring (Sum.elim (Q.α ∘ x) y)) :
    IsCoord.{w} f (Q.logTerms x y) := by
  intro T S g hg
  constructor
  · intro a b he t ht
    choose u hu hu' using fun i => term_eq_inr (ht (.inl i))
    choose v hv hv' using fun k => term_eq_inl (ht (.inr k))
    obtain ⟨r, hr, rf, ry⟩ := h.lift hg.surj hg.nil (congrArg ring he)
      (Sum.elim (T.α ∘ u) v) (by
        rintro (i|k)
        · show g.ring (T.α (u i)) = b.ring (Q.α (x i))
          rw [← g.comm, hu', b.comm]
        · exact hv' k)
    let c : Q.Hom T := ⟨r, hx.desc hg.tlog u fun i => (ry (.inl i)).symm⟩
    have cx (i) : c.map (x i) = u i := hx.desc_gen ..
    refine ⟨c, free_ext hx hg.slog hr ?_, trivial_ext hp hg.tlog rf, ?_⟩
    · intro i
      change g.map (c.map (x i)) = _
      rw [cx, hu']
    · rintro (i|k)
      · rw [hu]
        exact congrArg Sum.inr (cx i)
      · rw [hv]
        exact congrArg Sum.inl (ry (.inr k))
  · intro a b he h' hy
    have hm (i) : a.map (x i) = b.map (x i) := Sum.inr.inj (hy (.inl i))
    refine free_ext hx hg.tlog
      (h.ext hg.surj hg.nil (congrArg ring he) (congrArg ring h') ?_) hm
    rintro (i|k)
    · show a.ring (Q.α (x i)) = b.ring (Q.α (x i))
      rw [← a.comm, hm, b.comm]
    · exact Sum.inl.inj (hy (.inr k))

end PLRing.Hom
end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Deep.Frob.LogStalk

/-! # Stalks on log schemes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace LogSch

variable {S T U : LogSch}

/-- Stalk with pre-log ring API. Definitionally `S.PL.stalk x`.
The unfolded type name here can help synthesis of the `CommRing` instance. -/
abbrev stalk (S : LogSch) (x : S.X) : PLRing :=
  { A := S.X.Os x
    log := S.log.stalk x }

namespace Hom

abbrev stalkMap (f : S ⟶ T) (x : S.X) : (T.stalk (f.hom x)).Hom (S.stalk x) :=
  f.pl.stalk x

end Hom
end LogSch

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Deep.Frob.MainPD

/-!
# Principal PD ideals

A divided power structure on a principal ideal. It is determined by the divided powers
of the generator; all its axioms are polynomial identities (or existential polynomials)
in these. Thus it is stable under completely arbitrary base change. This is useful to extend
a PD ideal on a base to relative differential forms on any scheme, for Frobenius operations
in paper 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

/-- A generator of a principal ideal together with divided powers. -/
@[ext]
structure MainPD (A : Type*) [CommRing A] where
  π : A
  coeff : ℕ → A
  zero : coeff 0 = 1
  one : coeff 1 = π
  mem {n : ℕ} : n ≠ 0 → π ∣ coeff n
  mul (m n : ℕ) : coeff m * coeff n = Nat.choose (m + n) m * coeff (m + n)
  comp (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ a, coeff n = a * π ∧ a ^ m * coeff m = Nat.uniformBell m n * coeff (m * n)

namespace MainPD

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (P : MainPD A)

/-- PD ideal. -/
def ideal : Ideal A := Ideal.span {P.π}

lemma mem_iff {x : A} : x ∈ P.ideal ↔ P.π ∣ x := Ideal.mem_span_singleton

lemma mem_iff' {x : A} : x ∈ P.ideal ↔ ∃ a, x = a * P.π :=
  by simp only [P.mem_iff, dvd_def, mul_comm P.π]

lemma π_mem : P.π ∈ P.ideal := P.mem_iff.2 dvd_rfl

/-- Divided powers. -/
def pow (n : ℕ) (x : A) : A := by
  classical
  exact if hx : x ∈ P.ideal then (P.mem_iff'.mp hx).choose ^ n * P.coeff n else 0

lemma pow_mul (n : ℕ) (a : A) : P.pow n (a * P.π) = a ^ n * P.coeff n := by
  have ha := P.ideal.mul_mem_left a P.π_mem
  unfold pow
  rw [dite_eq_left ha]
  by_cases hn : n = 0
  · simp [hn]
  let b := (P.mem_iff'.mp ha).choose
  have hb : a * P.π = b * P.π := (P.mem_iff'.mp ha).choose_spec
  change b ^ n * _ = _
  obtain ⟨c, hc⟩ := P.mem hn
  rw [hc, ← mul_assoc, ← mul_assoc]
  congr 1
  clear hn hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ]
    rw [mul_assoc b, ih, mul_assoc, mul_left_comm b, ← hb]

def pd : DividedPowers P.ideal where
  dpow := P.pow
  dpow_null h := by unfold pow; rw [dite_eq_right h]
  dpow_zero h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.zero, pow_zero, one_mul]
  dpow_one h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.one, pow_one]
  dpow_mem hn h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul]
    exact P.ideal.mul_mem_left _ (P.mem_iff.mpr (P.mem hn))
  dpow_add hx hy := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, rfl⟩ := P.mem_iff'.mp hy
    rw [← add_mul, P.pow_mul, add_pow, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_assoc]
  dpow_mul h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, mul_assoc]
  mul_dpow h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul, ← pow_add, mul_left_comm]
  dpow_comp := by
    intro m n x hn hx
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, hb, h⟩ := P.comp m hn
    rw [P.pow_mul, hb, ← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, ← pow_mul',
      mul_assoc, h, mul_left_comm]

end MainPD
end OAI.NumberTheory.Transcendence.Deep
end
end

end

/-!
# Log schemes and Frobenius

Geometric ingredients for crystalline operations:

* The coordinate hypothesis `LogSch.Hom.HasCoord`, its stability under strict base
  change, and recognition of local models via ordinary smooth coordinates. Includes
  affine charts, étaleness of separable extensions of fields and of usual étale maps.
* Absolute log Frobenius, also for family diagrams, and a relative version.
* `IsReduction`: strict closed reduction cut out by an ideal from an affine chart.
  We give descriptions via base change, stalk equations, topology, and lifting.
* `Crys.Base`: the affine log PD bases used for operations. Morphisms must respect
  the chart but strictness isn't required.

-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

universe w u v

lemma AlgebraicGeometry.Scheme.Hom.Chart.nilCoord
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} {ι : Type*}
    [Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    RingHom.NilCoord.{w} (f.mapOs x) z where
  lift hs hn := h.coord.lift_mapOs_nil hs (fun x hx => mem_nilradical.mpr (hn x hx))
  ext _ hn := h.ext_mapOs_nil (fun x hx => mem_nilradical.mpr (hn x hx))

namespace OAI.NumberTheory.Transcendence

variable {S T : LogSch} {f : S ⟶ T}

namespace LogSch.Hom

variable {ι κ : Type*} [Finite ι] [Finite κ] {x : S.X}

lemma isCoord_free (ht : T.TrivialAt (f.hom x)) {z : ι → S.M x} {y : κ → S.X.Os x}
    (hz : (S.log.stalk x).IsFreeChart z)
    (hc : f.hom.Chart x (Sum.elim (S.α x ∘ z) y)) :
    PLRing.Hom.IsCoord.{0} (f.stalkMap x) ((S.stalk x).logTerms z y) :=
  .of_free ht hz hc.nilCoord

end LogSch.Hom
end OAI.NumberTheory.Transcendence

open Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence

variable {S T S₀ T₀ : LogSch} {A B : PLRing.{0, 0}}

namespace PLRingSh.Chart

variable (c : LogSch.Chart A S)

/-- Ideal induced by a chart. -/
def ideal (I : Ideal A.A) : S.X.IdealSheafData :=
  (Sp.ideal I).comap c.geom

/-- Closed reduction by an ideal coming from the chart. -/
structure IsReduction (I : Ideal A.A) (i : S₀ ⟶ S) : Prop where
  strict : i.IsStrict
  closed : IsClosedImmersion i.hom
  ker : i.hom.ker = c.ideal I

end PLRingSh.Chart

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Deep.Crys

/-- An affine log PD base with specified closed reduction. -/
structure Base where
  B : PLRing.{0, 0}
  S : LogSch
  chart : LogSch.Chart B S
  affine : chart.IsAffine
  log : B.log.IsLog
  cancel : IsCancelMul B.M
  pd : MainPD B.A
  nil : IsNilpotent pd.π
  safe : ∃ n : ℕ, 0 < n ∧ (n : B.A) = 0
  S₀ : LogSch
  ι : S₀ ⟶ S
  red : chart.IsReduction pd.ideal ι

namespace Base

/-- Morphism of such bases; includes the induced morphisms on schemes as data. -/
structure Hom (a b : Base) where
  scal : b.B.Hom a.B
  dp : b.pd.pd.IsDPMorphism a.pd.pd scal.ring
  hom : a.S ⟶ b.S
  pull : b.chart.pull hom = a.chart.pre scal
  sp : a.S₀ ⟶ b.S₀
  w : sp ≫ b.ι = a.ι ≫ hom

variable {a b c : Base}

attribute [reassoc (attr := simp)] Hom.w

end Base

end OAI.NumberTheory.Transcendence.Deep.Crys
