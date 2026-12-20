module

public import OAI.NumberTheory.Vojta.Comparison.LineBundle
public import OAI.NumberTheory.Vojta.Geometry.Comparison.VolumeCriterion
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleProperties
import OAI.NumberTheory.Vojta.Geometry.Comparison.TensorProduct
import OAI.NumberTheory.Vojta.Geometry.Comparison.VolumeGrowth
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings

/-! # Bigness, canonical line and log canonical line -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning logMeaning volumeSpec)
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

variable {k : Type} [Field k] {π : X ⟶ sp k}

/-! ### Positivity -/

private theorem global_iso (π : X ⟶ sp k) (e : M ≅ N) :
    letI := globals π M
    letI := globals π N
    Nonempty (Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤)) := by
  let := globals π M
  let := globals π N
  let f : Γ(M, ⊤) →ₗ[k] Γ(N, ⊤) := {
    __ := (e.hom.app ⊤).hom
    map_smul' a s := e.hom.app_smul (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) s }
  exact ⟨LinearEquiv.ofBijective f (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))⟩

private lemma Represents.dimensionOfSections_eq (h : Represents L M) (π : X ⟶ sp k) :
    dimensionOfSections π M = Geometry.h0 π L := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := global_iso π e
  let := globals π M
  let := globals π (sheaf L)
  exact f.finrank_eq

lemma Represents.big_iff [CharZero k] (π : X ⟶ sp k) [IsProper π] [IsIntegral X] (h : Represents L M) :
    OAI.NumberTheory.Vojta.Big π M ↔ Geometry.Big L := by
  obtain ⟨d, hd, hiff, _⟩ := (volumeSpec π L).growth
  have e (n) := (h.pow n).dimensionOfSections_eq π
  simp_rw [Big, e, ← hd, hiff]
  simp

/-! ### Uniqueness of the canonical bundle -/

private lemma kahler_unique (h : IsKaehlerDifferentialSheaf π M) (h' : IsKaehlerDifferentialSheaf π N) :
    Nonempty (M ≅ N) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  obtain ⟨f, hf⟩ := (hd N).surjective d'
  obtain ⟨g, hg⟩ := (hd' M).surjective d
  dsimp only at hf hg
  refine ⟨⟨f, g, (hd M).injective ?_, (hd' N).injective ?_⟩⟩
  · exact show (d.postcomp f.val).postcomp g.val = d from hf.symm ▸ hg
  · exact show (d'.postcomp g.val).postcomp f.val = d' from hg.symm ▸ hf

private def pre {P : X.Modules} {n : ℕ} (f : M ⟶ N) (b : Alt N P n) : Alt M P n where
  app U :=
    let g : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
      { (f.app U).hom with map_smul' := f.app_smul }
    (b.app U).compLinearMap g
  natural {U V} i v := by
    refine (b.natural i (fun j => f.app U (v j))).trans ?_
    exact congrArg (b.app V) (funext fun j =>
      ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op).symm (v j))

private def Factors {P Q : X.Modules} {n : ℕ}
    (a : Alt M P n) (b : Alt M Q n) (f : P ⟶ Q) :=
  ∀ U v, f.app U (a.app U v) = b.app U v

private lemma factor {P Q : X.Modules} {n : ℕ} (i : M ≅ N) {a : Alt M P n} {b : Alt N Q n}
    {f : P ⟶ Q} (hf : Factors a (pre i.hom b) f)
    {g : Q ⟶ P} (hg : Factors b (pre i.inv a) g) :
    Factors a a (f ≫ g) := by
  intro U v
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hf]
  refine (hg U (fun j => i.hom.app U (v j))).trans ?_
  refine congrArg (a.app U) (funext fun j => ?_)
  change (i.hom ≫ i.inv).app U (v j) = _
  rw [Iso.hom_inv_id]; rfl

private lemma exterior_unique {P Q : X.Modules} {n : ℕ}
    (h : IsExteriorPower M P n) (h' : IsExteriorPower N Q n) (i : M ≅ N) :
    Nonempty (P ≅ Q) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨f, hf⟩ := (ha Q (pre i.hom b)).exists
  obtain ⟨g, hg⟩ := (hb P (pre i.inv a)).exists
  exact ⟨⟨f, g,
    (ha P a).unique (factor i hf hg) (fun _ _ => rfl),
    (hb Q b).unique (factor i.symm hg hf) (fun _ _ => rfl)⟩⟩

/-- The common differential sheaf has a unique rank, as seen at any one stalk. -/
lemma canonical_unique [Nonempty X]
    (h : Canonical π M) (h' : Canonical π N) : Nonempty (M ≅ N) := by
  obtain ⟨_, n, A, kA, lA, mA⟩ := h
  obtain ⟨_, d, B, kB, lB, mB⟩ := h'
  obtain ⟨i⟩ := kahler_unique kA kB
  let x : X := Classical.ofNonempty
  obtain ⟨_, hx, _, ha⟩ := lA x
  obtain ⟨a, _⟩ := ha x hx
  obtain ⟨_, hx, _, hb⟩ := lB x
  obtain ⟨b, _⟩ := hb x hx
  have nd : n = d := by
    simpa using Fintype.card_congr ((a.map (stalkEquiv i x)).indexEquiv b)
  subst d
  exact exterior_unique mA mB i

variable [CharZero k] [IsIntegral X]

lemma canonical [IsProper π] [Smooth π] :
    Canonical π (sheaf (Geometry.canonical π)) := by
  obtain ⟨n, M, _, h, l, a, hA⟩ := (logMeaning π).canonical
  exact ⟨(represents_sheaf _).line, n, M, h, l, ⟨a.app, a.natural⟩,
    fun N b => hA N ⟨b.app, b.natural⟩⟩

lemma normalCrossings_iff (π : X ⟶ sp k) [IsProper π] [Smooth π] (D : X.IdealSheafData) :
    HasNormalCrossings D ↔ Geometry.NC π D.support ∧ D = vanishing D.support :=
  (logMeaning π).ncIdeal D

lemma divisor (π : X ⟶ sp k) [IsProper π] [Smooth π]
    {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧ D = vanishing (D.support : Set X) := by
  obtain ⟨h', e⟩ := (normalCrossings_iff π D).mp h
  refine ⟨?_, (effectiveCartier_iff D).mpr ?_, e⟩
  · rw [e]
    exact ((logMeaning π).divisor _ h').2.1
  · rw [e]
    have := QuasiCompact.compactSpace_of_compactSpace π
    exact h'.isCartier

lemma logCanonical_iff [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsLogCanonicalBundle π D M ↔ Represents (Geometry.logCanonical π D.support) M := by
  obtain ⟨_, eff, e⟩ := divisor π h
  let L := Geometry.canonical π
  let B := Geometry.cartierLine D
  have eq : Geometry.logCanonical π D.support = L * B :=
    congrArg (fun I => L * Geometry.cartierLine I) e.symm
  rw [eq]
  constructor
  · rintro ⟨_, _, k, b, ⟨i⟩⟩
    exact (Represents.mul (canonical_unique k canonical) ((lineOf_iff eff).mp b)).trans i.symm
  · rintro ⟨i⟩
    obtain ⟨j⟩ := (represents_sheaf L).mul (represents_sheaf B)
    exact ⟨_, _, canonical, (lineOf_iff eff).mpr (represents_sheaf _), ⟨i ≪≫ j.symm⟩⟩

theorem represents_logCanonicalBundle (π : X ⟶ sp k) [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    Represents (Geometry.logCanonical π D.support) (logCanonicalBundle π D) :=
  (logCanonical_iff h).mp
    (Classical.epsilon_spec (p := IsLogCanonicalBundle π D)
      ⟨_, (logCanonical_iff h).mpr (represents_sheaf _)⟩)

end OAI.NumberTheory.Vojta.Comparison
