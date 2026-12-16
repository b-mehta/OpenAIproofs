module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-! # Extension to nil thickenings

Smooth coordinates lift along nil thickenings, not necessarily
nilpotent. Étale coordinates give uniqueness; in fact two lifts
agree as soon as their reductions agree modulo an ideal contained
in the Jacobson radical.

Finally, a global lifting result for étale morphisms through any
universal homeomorphism. The proof is topological: a section after
base change is open. Thus its image comes from an open downstairs;
this open is itself isomorphic to the base by Mathlib's results on
universal injectivity, unramified morphisms and flat monomorphisms.
-/

@[expose] public section
noncomputable section

namespace RingHom

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {p : B →+* C} {ι : Type*} {z : ι → A}

section uniqueness

variable {a b : A →+* B}

lemma UnramCoord.ext_idempotent (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ∀ e ∈ ker p, IsIdempotentElem e → e = 0)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b := by
  let I := Ideal.span ((fun x ↦ a x - b x) '' ft.finset)
  have fg : I.FG := Submodule.fg_span (ft.finset.finite_toSet.image _)
  have hle : I ≤ ker p := by
    rw [Ideal.span_le]
    rintro _ ⟨x, _, rfl⟩
    exact mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact RingHom.congr_fun he x)
  have hI : (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp b :=
    ft.ext (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
      fun x hx ↦ Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨x, hx, rfl⟩)
  have sq : I ^ 2 ≤ I := Ideal.pow_le_self (by decide)
  have nilp : IsNilpotent (ker (Ideal.Quotient.factor sq)) := by
    use 2
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  let q := Ideal.Quotient.mk (I ^ 2)
  have hq : q.comp a = q.comp b :=
    hu.ext nilp (by simpa [← RingHom.comp_assoc, q] using hI)
      (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
      (fun i ↦ congrArg _ (hz i))
  have hidem : I ^ 2 = I :=
    sq.antisymm (Ideal.span_le.mpr (by
      rintro _ ⟨x, _, rfl⟩
      exact Ideal.Quotient.eq.mp (RingHom.congr_fun hq x)))
  obtain ⟨e, he, eI⟩ := (Ideal.isIdempotentElem_iff_of_fg _ fg).mp (by
    rw [IsIdempotentElem, ← pow_two, hidem])
  have eq : I = ⊥ := by
    rw [eI] at hle ⊢
    rw [hp _ (hle (Submodule.mem_span_singleton_self _)) he, Submodule.span_zero_singleton]
  exact RingHom.ext fun x ↦ sub_eq_zero.mp (show a x - b x ∈ (⊥ : Ideal B) by
    rw [← eq]
    exact Ideal.Quotient.eq.mp (RingHom.congr_fun hI x))

lemma UnramCoord.ext_jacobson (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ker p ≤ (⊥ : Ideal B).jacobson)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b := by
  refine hu.ext_idempotent ft (fun e he hid ↦ ?_) he hab hz
  exact (Ideal.mem_jacobson_bot.mp (hp he) (-1)).mul_left_eq_zero.mp
    (by rw [mul_neg_one, mul_add, mul_neg, hid.eq, mul_one, neg_add_cancel])

lemma UnramCoord.ext_nil (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ker p ≤ nilradical B)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  hu.ext_jacobson ft (hp.trans Ideal.radical_le_jacobson) he hab hz

lemma UnramCoord.ext_local [IsLocalRing B] [Nontrivial C]
    (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  hu.ext_jacobson ft (by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (ker_ne_top _)) he hab hz

end uniqueness

open MvPolynomial

/-- A solution of a finite presentation modulo a kernel
descends modulo a finitely generated subideal. -/
lemma FinitePresentation.exists_lift_fg (fp : f.FinitePresentation)
    (surj : Function.Surjective p)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ (I : Ideal B) (_ : I.FG) (g : B ⧸ I →+* C),
      g.comp (Ideal.Quotient.mk I) = p ∧
      ∃ b : A →+* B ⧸ I, g.comp b = a ∧ b.comp f = (Ideal.Quotient.mk I).comp r := by
  let := f.toAlgebra
  have : Algebra.FinitePresentation R A := fp
  obtain ⟨n, e, se, fg⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  let q := e.toRingHom
  have qf : q.comp MvPolynomial.C = f := e.comp_algebraMap
  choose v hv using fun i ↦ surj (a (q (X i)))
  let t := eval₂Hom r v
  have tf : t.comp MvPolynomial.C = r := eval₂Hom_comp_C ..
  have pt : p.comp t = a.comp q := by
    refine ringHom_ext' (by rw [RingHom.comp_assoc, RingHom.comp_assoc, qf, tf, h])
      fun i ↦ ?_
    simpa [t] using hv i
  let I := (ker q).map t
  have hi : I ≤ ker p := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change (p.comp t) x = 0
    rw [pt, comp_apply, mem_ker.mp hx, map_zero]
  let k := Ideal.Quotient.mk I
  let g := Ideal.Quotient.lift I p (fun _ hx ↦ hi hx)
  have gk : g.comp k = p := rfl
  have hk : ker q ≤ ker (k.comp t) :=
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let b := q.liftOfSurjective se ⟨k.comp t, hk⟩
  have bq : b.comp q = k.comp t := q.liftOfSurjective_comp ..
  refine ⟨I, Ideal.FG.map fg t, g, gk, b, (cancel_right (f := q) se).mp ?_, ?_⟩
  · rw [RingHom.comp_assoc, bq, ← RingHom.comp_assoc, gk, pt]
  · rw [← qf, ← RingHom.comp_assoc, bq, RingHom.comp_assoc, tf]

lemma FormallySmooth.lift_nil (hf : f.FormallySmooth) (fp : f.FinitePresentation)
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  obtain ⟨I, fg, g, hg, c, gc, cf⟩ := fp.exists_lift_fg surj h
  have hi : I ≤ ker p := by
    intro x hx
    rw [← hg, mem_ker, comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have nilp : IsNilpotent (ker (Ideal.Quotient.mk I)) := by
    rw [Ideal.mk_ker]
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hi.trans hp) fg
    exact ⟨n, le_bot_iff.mp hn⟩
  obtain ⟨b, hb, bf⟩ := hf.lift Ideal.Quotient.mk_surjective nilp cf.symm
  exact ⟨b, by rw [← hg, RingHom.comp_assoc, hb, gc], bf⟩

lemma FormalCoord.lift_nil [_root_.Finite ι] (hf : f.FormalCoord z) (fp : f.FinitePresentation)
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  have : (eval₂Hom f z).FinitePresentation :=
    .of_comp_finiteType MvPolynomial.C (by rwa [eval₂Hom_comp_C])
      (finiteType_algebraMap.mpr inferInstance)
  obtain ⟨b, pb, hb⟩ := FormallySmooth.lift_nil hf this surj hp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  exact ⟨b, pb, RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hb (MvPolynomial.C x),
    fun i ↦ by simpa using RingHom.congr_fun hb (X i)⟩

private lemma local_of_nil (surj : Function.Surjective p) (hp : ker p ≤ nilradical B) :
    IsLocalHom p := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨b, rfl⟩ := surj y
  have h : IsNilpotent (1 - x * b) :=
    mem_nilradical.mp (hp (by rw [mem_ker, map_sub, map_one, map_mul, hy, sub_self]))
  have hu : IsUnit (x * b) := by simpa using h.isUnit_one_sub
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  exact .of_mul_eq_one (b * c) (by rwa [← mul_assoc])

private lemma localization_lift [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp (algebraMap R A)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp (algebraMap R A) = r := by
  have := local_of_nil surj hp
  have hr (x : M) : IsUnit (r x) := by
    rw [← isUnit_map_iff p, ← comp_apply, h]
    exact (IsLocalization.map_units _ x).map a
  let b : A →+* B := IsLocalization.lift hr
  have hb : b.comp (algebraMap R A) = r := RingHom.ext (IsLocalization.lift_eq hr)
  exact ⟨b, IsLocalization.ringHom_ext M (by rw [RingHom.comp_assoc, hb, h]), hb⟩

end RingHom

namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {X S : Scheme.{u}} {x : X} {ι : Type*}

namespace Scheme.Hom

variable {f : X ⟶ S}

section

variable {B C : Type*} [CommRing B] [CommRing C] {p : B →+* C}
  {z : ι → X.Os x}

lemma Coord.lift_mapOs_nil [Finite ι] (hf : f.Coord x z)
    (surj : Function.Surjective p) (hp : RingHom.ker p ≤ _root_.nilradical B)
    {r : S.Os (f x) →+* B} {a : X.Os x →+* C} (h : p.comp r = a.comp (f.mapOs x))
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : X.Os x →+* B, p.comp b = a ∧ b.comp (f.mapOs x) = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V, hxV, e, t, -, hV, ht, fp, hc⟩ :=
    hf.exists_affine hU hx (W := ⊤) trivial
  obtain ⟨b, pb, hb, hz⟩ := hc.lift_nil fp surj hp
    (r := r.comp (S.germOs U _ hx)) (a := a.comp (X.germOs V _ hxV))
    (by rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, comp_germOs_appLE _ e hxV,
      RingHom.comp_assoc]) v (by simpa only [RingHom.comp_apply, ht])
  let := (X.germOs V x hxV).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk _
  obtain ⟨c, pc, cb⟩ := RingHom.localization_lift (a := a)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl surj hp pb
  change c.comp (X.germOs ..) = b at cb
  refine ⟨c, pc, ?_, fun i ↦ by rw [← ht, ← RingHom.comp_apply, cb, hz]⟩
  let := (S.germOs U (f x) hx).toAlgebra
  have : IsLocalization.AtPrime (S.Os (f x)) (hU.primeIdealOf ⟨_, hx⟩).asIdeal :=
    hU.isLocalization_stalk _
  apply IsLocalization.ringHom_ext (hU.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl
  change (c.comp _).comp (S.germOs U _ hx) = _
  rw [RingHom.comp_assoc, comp_germOs_appLE _ e hxV, ← RingHom.comp_assoc, cb]
  exact hb

lemma Chart.ext_mapOs_nil (hf : f.Chart x z)
    (hp : RingHom.ker p ≤ _root_.nilradical B)
    {a b : X.Os x →+* B} (he : p.comp a = p.comp b)
    (h : a.comp (f.mapOs x) = b.comp (f.mapOs x))
    (hz : ∀ i, a (z i) = b (z i)) :
    a = b :=
  hf.formal.unramCoord.ext_nil hf.fpAt.essFiniteType hp he h hz

end

open Scheme.pt

variable {B C : Type u} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
  {p : B →+* C}

omit [IsLocalRing B] in
private lemma ptOs_map (r : X.Os x →+* B) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

lemma pt_ext_of_unramCoord_local (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    (ft : (f.mapOs x).EssFiniteType) [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext_local (p := p) ft
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_map, ptOs_map_evalOs', ← ptOs_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma Chart.ext_local (z : ι → X.Raw) (hf : f.Chart x (fun i ↦ z i x))
    [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b :=
  pt_ext_of_unramCoord_local z hf.formal.unramCoord hf.fpAt.essFiniteType hx hp he hz

end Scheme.Hom

end AlgebraicGeometry
