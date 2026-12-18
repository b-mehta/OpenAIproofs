module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.EtaleOrbits
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.LimitFields

/-!
# Choosing a field for the arithmetic limit

Realize the invariant field in the internal rationals and construct
the subfield of small height used in the logarithmic Jacobian bound.
-/

namespace OAI.NumberTheory.EffectiveVojta.Transfer

/-- A finite invariant-field extension containing conjugate copies of K. -/
public structure Packet (G K : Type) [Group G] [Field K] where
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)

namespace Packet
attribute [instance] fieldE charE fgE act fieldL charL alg finite

end Packet

open IntermediateField OAI.NumberTheory.Transcendence.Fields

variable {U : Type} [Field U] [CharZero U]

/-- Given a finitely generated field F and a possibly large field k of constants,
extract a finitely generated k₀ capturing all algebraic dependence over k
among tuples in the compositum F k₀. -/
private lemma capture (F k : IntermediateField ℚ U) (hF : F.FG) :
    ∃ k₀ : IntermediateField ℚ U, k₀.FG ∧ k₀ ≤ k ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ k₀ ⊔ F) →
        AlgebraicIndependent k₀ x → AlgebraicIndependent k x := by
  let d (K : IntermediateField ℚ U) := dSpan ℚ (K : Set U)
  have hdF : (d F).FG := by
    obtain ⟨s, hs⟩ := hF
    rw [← hs]
    unfold d
    rw [dSpan_adjoin]
    exact Submodule.fg_span (s.finite_toSet.image _)
  -- Enclose dF ∩ dk in dk₀.
  obtain ⟨s, hs⟩ : (d F ⊓ d k).FG := hdF.of_le inf_le_left
  have h : Submodule.span U (s : Set _) ≤ d k := hs.symm ▸ inf_le_right
  obtain ⟨t, ht, hst⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.mp h)
  obtain ⟨a, ha, hf, he⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  let k₀ := adjoin ℚ a
  have hk : k₀ ≤ k := adjoin_le_iff.mpr ha
  have h₀ : d F ⊓ d k ≤ d k₀ := by
    rw [← hs]
    unfold d k₀
    rw [dSpan_adjoin, dSpan, he]
    exact Submodule.span_le.mpr hst
  -- The intersection can now be computed exactly.
  have h₁ : d (k₀ ⊔ F) ⊓ d k = d k₀ := by
    rw [show d (k₀ ⊔ F) = d k₀ ⊔ d F from dSpan_sup ..,
      sup_inf_assoc_of_le _ (dSpan_mono hk), sup_eq_left.mpr h₀]
  refine ⟨k₀, fg_adjoin_of_finite hf, hk, fun {I} x hm hx => ?_⟩
  rw [ai_field_iff] at hx ⊢
  have hx' : dSpan ℚ (Set.range x) ≤ d (k₀ ⊔ F) :=
    dSpan_mono (Set.range_subset_iff.mpr hm)
  exact ⟨hx.1, fun _ l r => hx.2 l ((le_inf (l.trans hx') r).trans h₁.le)⟩

private abbrev overQ (k : Subfield U) : IntermediateField ℚ U :=
  k.toIntermediateField fun q =>
    show (q : U) ∈ k from map_ratCast k.subtype q ▸ (q : k).property

variable {R : Type} [Field R] [CharZero R]

private lemma factor (r : R →+* U) {L : Type} [Field L] [CharZero L]
    (f : L →+* U) (hf : ∀ x, f x ∈ Set.range r) :
    ∃ ψ : L →+* R, ∀ x, r (ψ x) = f x := by
  let e := AlgEquiv.ofInjectiveField r.toRatAlgHom
  let g := f.toRatAlgHom.codRestrict r.toRatAlgHom.range hf
  exact ⟨(e.symm.toAlgHom.comp g).toRingHom, fun x =>
    congrArg Subtype.val (e.apply_symm_apply (g x))⟩

variable {G K : Type} [Group G] [MulSemiringAction G U]

private lemma augment (B : Subfield U) (F : Subfield U) [IsInvariantSubfield G F]
    [Algebra.EssFiniteType ℚ F] (hF : F ≤ B)
    (k : IntermediateField ℚ U) (hb : k ≤ overQ B)
    (hk : ∀ x ∈ k, ∀ g : G, g • x = x) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      F ≤ E ∧ E ≤ B ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ E) →
        AlgebraicIndependent (↥(k ⊓ overQ E)) x → AlgebraicIndependent k x := by
  have fg : (overQ F).FG := essFiniteType_iff.mp (inferInstanceAs (Algebra.EssFiniteType ℚ F))
  obtain ⟨k₀, fg₀, hk₀, h⟩ := capture _ k fg
  let e := k₀ ⊔ overQ F
  have left : k₀ ≤ e := le_sup_left
  have right : overQ F ≤ e := le_sup_right
  refine ⟨e.toSubfield, essFiniteType_iff.mpr (fg_sup fg₀ fg), ⟨?_⟩, right,
    show e ≤ overQ B from sup_le (hk₀.trans hb) hF, fun x hx hx' =>
      h x hx (hx'.mono_base (le_inf hk₀ left))⟩
  intro g x hx
  suffices e ≤ e.comap (MulSemiringAction.toRingHom G U g).toRatAlgHom from this hx
  refine sup_le (fun y hy => ?_) (fun _ hy => right (IsInvariantSubfield.smul_mem g hy))
  change g • y ∈ e
  rw [hk y (hk₀ hy)]
  exact left hy

variable [Finite G] [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- Package up conjugate subfields in the ambient G-field U,
with invariant field R. Here B is a bounding field,
k a field of constants, and u a marked element.

Find a finitely generated G-stable E inside both U and B,
containing u and the conjugate fields, and such that on its
invariant field L the algebraic dependence over k can already
be seen over k ∩ L.
-/
public lemma exists_packet
    (r : R →+* U) (hr : ∀ x, (∀ g : G, g • x = x) ↔ x ∈ Set.range r)
    (θ : G → K →+* U) (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (B : Subfield U) (hb : ∀ g x, θ g x ∈ B)
    (k : Subfield R) (hk : ∀ x ∈ k, r x ∈ B)
    (u : R) (hu : r u ∈ B) :
    ∃ (W : Packet G K) (φ : W.E →+* U) (ψ : W.L →+* R),
      (∀ x, φ x ∈ B) ∧
      (∀ (g : G) x, φ (g • x) = g • φ x) ∧
      (∀ g x, φ (W.θ g x) = θ g x) ∧
      (∀ x, r (ψ x) = φ (algebraMap W.L W.E x)) ∧
      u ∈ Set.range ψ ∧
      ∀ {I : Type} (x : I → W.L), AlgebraicIndependent (k.comap ψ) x →
        AlgebraicIndependent k (ψ ∘ x) := by
  -- Find E by the stable-field lemma followed by the augmentation.
  obtain ⟨F, _, _, hθF, huF, hFB⟩ :=
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.stable θ hθ (r u) ((hr _).mpr ⟨_, rfl⟩) B hb hu
  let kU := (overQ k).map r.toRatAlgHom
  have hkU : kU ≤ overQ B := map_le_iff_le_comap.mpr hk
  have hfix : ∀ x ∈ kU, ∀ g : G, g • x = x := by
    rintro _ ⟨y, _, rfl⟩
    exact (hr _).mpr ⟨y, rfl⟩
  obtain ⟨E, _, _, hFE, hEB, hai⟩ := augment B F hFB kU hkU hfix

  -- Realize L inside R.
  let L := FixedPoints.subfield G (↥E)
  let f := E.subtype.comp L.subtype
  obtain ⟨ψ, hψ⟩ := factor r f fun x =>
    (hr _).mp (fun g => congrArg Subtype.val (x.property g))
  have lift {z : R} (hz : r z ∈ E) : z ∈ Set.range ψ := by
    let y : L := ⟨⟨_, hz⟩, fun g => Subtype.ext ((hr _).mpr ⟨_, rfl⟩ g)⟩
    exact ⟨y, r.injective (hψ y)⟩
  let W : Packet G K := {
    E := E
    θ g := (θ g).codRestrict E (fun x => hFE (hθF g x))
    smul_θ g h x := Subtype.ext (hθ g h x)
    L := L
    fixed x := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  }
  refine ⟨W, E.subtype, ψ, fun x => hEB x.property, fun _ _ => rfl, fun _ _ => rfl,
    hψ, lift (hFE huF), ?_⟩

  -- Algebraic independence.
  intro I x hx
  let ι := (r.comp ψ).toRatAlgHom
  change AlgebraicIndependent (overQ (k.comap ψ)) x at hx
  change AlgebraicIndependent (overQ k) _
  apply (ai_map_iff r.toRatAlgHom).mp
  have mem (y : L) : ι y ∈ E := by
    show r (ψ y) ∈ E
    rw [hψ]
    exact y.val.property
  refine hai (ι ∘ x) (fun i => mem (x i)) (((ai_map_iff ι).mpr hx).mono_base ?_)
  rintro _ ⟨⟨z, hz, rfl⟩, hE⟩
  obtain ⟨y, rfl⟩ := lift hE
  exact ⟨y, hz, rfl⟩

end OAI.NumberTheory.EffectiveVojta.Transfer

end

/-!
# Tensor valuation estimate

We apply the Vojta library's slope tensor bound over the invariant field L of a
packet of conjugates. A globally valued field on E must satisfy LogJac over ℚ on restriction
to L. `Covers` gives purely local conditions for a price p to pay for
a given chart. The conclusion `pay` states that any system of costs
covering all copies must have nonnegative average for at least one copy.

Adapted from `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Packet

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian MeasureTheory

variable {G K I : Type} [Group G] [Field K] (W : Packet G K)
local notation "inc" => algebraMap (Packet.L W) (Packet.E W)

public instance : Countable W.E := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.countable W.E
public instance : Countable W.L := (inc).injective.countable

section Spot

variable (w : AbsoluteValue W.E ℝ) (hw : IsNonarchimedean w) (τ : ℝ) (g : G)

/-- The prime-step parameter is τ; the price p is nonnegative. Nothing
more is required at zero step, nor in case of good reduction (all tests
zero or unit). Otherwise L must have a uniformizer of log-value −τ. A
full step must be paid if any coordinate in this conjugate is a non-unit,
and in any case p must cover log-values up to (excluding) τ in the field
fixed by the pointwise stabilizer of this conjugate. -/
@[expose] public def Covers (x : I → K) (p : ℝ) : Prop :=
  0 ≤ p ∧
    (0 < τ →
     ¬ (∀ a, Real.log (w (tests (fun h i => W.θ h (x i)) a)) = 0) →
     (∃ t, Real.log (w (inc t)) = -τ) ∧
     (∀ i, Real.log (w (W.θ g (x i))) ≠ 0 → τ ≤ p) ∧
     ∀ z, (∀ h : G, (∀ y, h • W.θ g y = W.θ g y) → h • z = z) →
       Real.log (w z) < τ → Real.log (w z) ≤ p)

private def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, (τ = 0 ∨ w (inc z) = 1) → w (inc (d z / z)) ≤ 1}

include hw in
private lemma ball_integral {d} (hd : d ∈ W.ball w τ)
    (z) (hz : w (inc z) ≤ 1) :
    w (extend W.E d (KaehlerDifferential.D ℚ W.E (inc z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : w (inc y) = 1) : w (inc (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : w (inc (z + 1)) = 1 := by
    rw [map_add, map_one, hw.add_eq_right_of_lt w.map_neg, map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1

private lemma powers (pos : 0 < τ)
    (gap : ∀ z, Real.log (w (inc z)) ≤ 0 ∨ τ ≤ Real.log (w (inc z)))
    {t} (he : Real.log (w (inc t)) = -τ) (ht : 0 < w (inc t))
    (z) (hz : z ≠ 0) :
    ∃ n : ℤ, w (inc z) = w (inc t) ^ n := by
  have hz' := w.pos ((map_ne_zero inc).mpr hz)
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico pos (Real.log (w (inc z))) 0
  change _ ∈ Set.Ico _ _ at hn
  rw [zero_add, zsmul_eq_mul] at hn
  have h := gap (z * t ^ n)
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, Real.log_mul hz'.ne' (zpow_pos ht n).ne',
    Real.log_zpow, he, mul_neg, ← sub_eq_add_neg] at h
  refine ⟨-n, Real.log_injOn_pos hz' (zpow_pos ht _) ?_⟩
  rw [Real.log_zpow, he, Int.cast_neg, neg_mul_neg]
  exact sub_eq_zero.mp (le_antisymm (h.resolve_right hn.2.not_ge) hn.1)

private lemma unit (z : W.E) (h : Real.log (w z) = 0) (hz : z ≠ 0) :
    w z = 1 :=
  Real.log_injOn_pos (w.pos hz) (Set.mem_Ioi.mpr zero_lt_one) (h.trans Real.log_one.symm)

include hw

private lemma spot [Fintype I] [DecidableEq I] [Finite G] (nonneg : 0 ≤ τ)
    (gap : ∀ z, Real.log (w (inc z)) ≤ 0 ∨ τ ≤ Real.log (w (inc z)))
    (triv : ∀ q, w (algebraMap ℚ W.E q) ≤ 1)
    {x : I → K} (hx : ∀ i, x i ≠ 0) {p} (hp : W.Covers w τ g x p)
    (d : I → Derivation ℚ W.L W.L) (hd : ∀ i, d i ∈ W.ball w τ) :
    w (logdet d (fun i => W.θ g (x i))) ≤ Real.exp p := by
  have hn := Real.one_le_exp hp.1
  rcases nonneg.eq_or_lt with hτ | hτ
  · -- Logarithmic case
    refine (DlogIsometry.det_log w hw W.L dlogIsometry triv _ (fun i z => ?_) _).trans hn
    simpa only [extend_dlog] using hd i z (.inl hτ.symm)
  have integ i := W.ball_integral w hw τ (hd i)
  by_cases clean : ∀ a, Real.log (w (tests (fun h i => W.θ h (x i)) a)) = 0
  · -- Étale case
    have hunit h i : w (W.θ h (x i)) = 1 :=
      W.unit w _ (clean (.inl (h, i))) ((map_ne_zero _).mpr (hx i))
    refine (DlogIsometry.det_etale w hw W.L _ integ _ (hunit g) fun i => ?_).trans hn
    refine DlogIsometry.orbit_etale w hw W.L G (fun z => (W.fixed z).mp) _
      (fun h => by rw [W.smul_θ, hunit]) fun h => ?_
    rw [W.smul_θ]
    exact fun hne => W.unit w _ (clean (.inr (g, h * g, i))) (sub_ne_zero.mpr hne)
  -- Discrete uniformizer case
  obtain ⟨⟨t, he⟩, pay, round⟩ := hp.2 hτ clean
  have ht : 0 < w (inc t) := w.pos fun h0 => (neg_neg_of_pos hτ).ne (by simp [← he, h0])
  have hlt : w (inc t) < 1 := (Real.log_neg_iff ht).mp (he ▸ neg_neg_of_pos hτ)
  have bounds := DlogIsometry.det_discrete w hw W.L dlogIsometry triv t ht hlt
    (W.powers w τ hτ gap he ht) _ integ (fun i => W.θ g (x i))
  rw [← Real.exp_log ht, he, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ i, Real.log (w (W.θ g (x i))) = 0
  · rcases le_or_gt (w (logdet d (fun i => W.θ g (x i)))) 0 with h|h
    · exact h.trans (Real.exp_pos _).le
    have hs := bounds.2 fun i => W.unit w _ (hu i) ((map_ne_zero _).mpr (hx i))
    refine (Real.log_le_iff_le_exp h).mp (round _ (fun h fix => ?_)
      ((Real.log_lt_iff_lt_exp h).mpr hs))
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun i => fix (x i))
  · exact bounds.1.trans (Real.exp_le_exp.mpr (pay _ (not_forall.mp hu).choose_spec))

end Spot

/-- The global covering estimate. -/
public theorem pay [Finite G] [CharZero K] {V A : Type} [MeasurableSpace V]
    (P : GloballyValuedField W.E V) (τ : V → ℝ)
    (triv : ∀ v q, P.abs v (algebraMap ℚ W.E q) ≤ 1)
    (hs : (ArithmeticLimit.restrict P inc).Steps τ)
    (hj : (ArithmeticLimit.restrict P inc).LogJac ℚ τ)
    [Fintype I] [DecidableEq I] (b : Module.Basis I K Ω[K⁄ℚ])
    (f : A → I → K) (J : A → K)
    (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i)))
    (hn : ∀ a, J a ≠ 0)
    (C : G → V → ℝ)
    (hint : ∀ g, Integrable (C g) P.μ)
    (hC : ∀ g v, ∃ a,
      W.Covers (P.abs v) (τ v) g (f a) (C g v + Real.log (P.abs v (W.θ g (J a))))) :
    ∃ g, 0 ≤ ∫ v, C g v ∂P.μ := by
  let := Fintype.ofFinite G
  by_contra! neg
  have hneg : (∫ v, ∑ g, C g v ∂P.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => neg g) Finset.univ_nonempty

  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  let R := ArithmeticLimit.restrict P inc
  have tr v q : R.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change P.abs v (inc _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact triv v q
  have := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finite_der W.L W.E
  refine hneg.not_ge (tensorBound InvariantTheory.tensorPrinciple dlogIsometry W.L V ℚ R τ
    (.of_forall tr) hs hj _ m hm _ (integrable_finsetSum _ (fun g _ => hint g)) ?_)
  filter_upwards [hs.nonneg, hs.discrete] with v nonneg gap
  refine localBound (P.abs v) (P.nonarch v) (W.ball (P.abs v) (τ v)) (fun g => C g v)
    (fun g => ?_)
  obtain ⟨a, hp⟩ := hC g v
  refine ⟨a, fun d hd => (W.spot (P.abs v) (P.nonarch v) (τ v) g nonneg gap
    (triv v) (hf a) hp d hd).trans_eq ?_⟩
  rw [Real.exp_add, Real.exp_log ((P.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end OAI.NumberTheory.EffectiveVojta.Transfer.Packet
