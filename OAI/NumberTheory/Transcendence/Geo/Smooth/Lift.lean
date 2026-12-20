module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

universe u

namespace RingHom

variable {R A : Type u} [CommRing R] [CommRing A]

lemma isLocalRing_of_thickening {D B : Type*} [CommRing D] [CommRing B]
    [IsLocalRing B] (p : D →+* B) (surj : Function.Surjective p) (h : IsNilpotent (ker p)) :
    IsLocalRing D := by
  have unit {x} (hx : IsUnit (p x)) : IsUnit x :=
    h.isUnit_quotient_mk_iff.mp ((isUnit_map_iff (quotientKerEquivOfSurjective surj) _).mp hx)
  have := p.domain_nontrivial
  exact ⟨fun {a b} hab ↦ (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show p a + p b = 1 by rw [← map_add, hab, map_one])).imp unit unit⟩

lemma FormalCoord.of_lift_small [Nontrivial A] {ι : Type*} {z : ι → A} {f : R →+* A}
    (h : ∀ ⦃D : Type u⦄ [CommRing D] (p : D →+* A),
    Function.Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  have : Small.{u} ι := by
    classical
    refine small_of_injective (f := z) fun i j hij ↦ ?_
    let p := (TrivSqZeroExt.fstHom A A A).toRingHom
    let v (k : ι) : TrivSqZeroExt A A := ⟨z k, if i = k then 1 else 0⟩
    obtain ⟨b, _, _, hb⟩ := h p (fun x ↦ ⟨⟨x, 0⟩, rfl⟩) (TrivSqZeroExt.kerIdeal_sq ..)
      ((algebraMap A _).comp f) (by ext; simp [p]) v (fun _ ↦ rfl)
    have hv : v i = v j := by rw [← hb, ← hb, hij]
    by_contra hn
    have : (1 : A) = 0 := by simpa [v, hn] using congrArg TrivSqZeroExt.snd hv
    exact one_ne_zero this
  let e := equivShrink.{u} ι
  suffices f.FormalCoord (z ∘ e.symm) by
    simpa [Function.comp_def] using this.restrict e.injective
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq r hr (v ∘ e)
    (fun i ↦ by simpa using hv (e i))
  exact ⟨b, hp, hb, fun i ↦ by simpa using hz (e.symm i)⟩

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

omit [IsLocalRing A] in
private lemma ptOs_pt_map (r : X.Os x →+* A) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

private lemma eval_ptOs_map (r : X.Os x →+* A)
    (h : ((X.ptOs x).map r).support = x) (s : X.Raw) :
    ((X.ptOs x).map r).eval s = r (s x) := by
  rw [eval_def' _ _ h, evalOs'_ptOs_map]

lemma Coord.lift (z : ι → X.Raw) (hf : f.Coord x (fun i ↦ z i x))
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a)
    (v : ι → B) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  have := IsLocalHom.of_surjective p surj
  have hs : r.support = f x := by rw [← support_map r p, hr, support_pt, hx]
  have hc : p.comp (r.evalOs' _ hs) = (a.evalOs' x hx).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← ptOs_pt_map, ← map_map, ptOs_map_evalOs', ptOs_map_evalOs', hr]
  obtain ⟨b, hp, hb, hz⟩ := hf.formal.lift surj nilp hc v
    (fun i ↦ (hv i).trans (eval_def' a x hx (z i)))
  have hm : ((X.ptOs x).map b).map p = a := by rw [map_map, hp, ptOs_map_evalOs']
  have hs' : ((X.ptOs x).map b).support = x := by rw [← support_map _ p, hm, hx]
  exact ⟨_, hm, by rw [ptOs_pt_map, hb, ptOs_map_evalOs'],
    fun i ↦ (eval_ptOs_map b hs' (z i)).trans (hz i)⟩

lemma Coord.of_lift (z : ι → X.Raw) (fp : f.FPAt x)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (r : S.pt B) (a : X.pt A), a.support = x → r.map p = f.pt a →
      ∀ v : ι → B, (∀ i, p (v i) = a.eval (z i)) →
      ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i) :
    f.Coord x (fun i ↦ z i x) := by
  refine ⟨fp, .of_lift_small fun D _ p surj sq r hr v hv ↦ ?_⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq ((S.ptOs (f x)).map r) (X.ptOs x)
    (support_ptOs _) (by rw [map_map, hr, pt_ptOs]) v (fun i ↦ by simpa using hv i)
  have hs : b.support = x := by rw [← support_map b p, hp, support_ptOs]
  refine ⟨b.evalOs' x hs, ptOs_map_injective x ?_, ptOs_map_injective _ ?_,
    fun i ↦ (eval_def' b x hs (z i)).symm.trans (hz i)⟩
  · rw [← map_map, ptOs_map_evalOs', hp, map_id]
  · rw [← ptOs_pt_map, ptOs_map_evalOs', hb]

lemma unramCoord_of_pt_ext (z : ι → X.Raw)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (a b : X.pt B), a.support = x → a.map p = b.map p →
      f.pt a = f.pt b → (∀ i, a.eval (z i) = b.eval (z i)) → a = b) :
    (f.mapOs x).UnramCoord (fun i ↦ z i x) := by
  refine .of_ext fun D _ p sq a b ha hb hab hz ↦ ?_
  have surj : Function.Surjective p := fun r ↦ ⟨a r, RingHom.congr_fun ha r⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  have hs : ((X.ptOs x).map a).support = x := by
    rw [← support_map _ p, map_map, ha, map_id, support_ptOs]
  have ht : ((X.ptOs x).map b).support = x := by
    rw [← support_map _ p, map_map, hb, map_id, support_ptOs]
  refine ptOs_map_injective x (h p surj sq _ _ hs (by rw [map_map, map_map, ha, hb])
    (by rw [ptOs_pt_map, ptOs_pt_map, hab]) fun i ↦ ?_)
  rw [eval_ptOs_map a hs, eval_ptOs_map b ht, hz]

lemma chart_iff {w : ι → X.Os x} :
    f.Chart x w ↔ f.Coord x w ∧ (f.mapOs x).UnramCoord w :=
  ⟨fun h ↦ ⟨h.coord, h.formal.unramCoord⟩, fun ⟨c, u⟩ ↦
    ⟨c.fpAt, RingHom.formalChart_iff.mpr ⟨c.formal, u⟩⟩⟩

lemma SmoothAt.lift (hf : f.SmoothAt x)
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r := by
  obtain ⟨b, hb, hb', -⟩ := Coord.lift Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  exact ⟨b, hb, hb'⟩

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X}
  {j : S' ⟶ S} {x' : X'}

end AlgebraicGeometry.Scheme.Hom
