module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Lift
public import OAI.NumberTheory.Transcendence.Geo.Log.Diff
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations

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
