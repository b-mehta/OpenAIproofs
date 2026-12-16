module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BoundaryLine
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Line of a boundary

`Cuts I L s` means the regular section `s` of `L` cuts out `I`.
For effective Cartier `I`, this characterizes the pair up to isomorphism.
We realize our chosen section and line, and compare under basic operations.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence LineBundle
open scoped nonZeroDivisors

structure Cuts (I : X.IdealSheafData) (L : X.Line) (s : X.Raw) : Prop where
  reg : L.Reg s
  stalk : ∀ x, I.stalk x = Ideal.span {s x}

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

lemma cuts_cartier (h : I.IsCartier) :
    Cuts I (cartierLine I) (cartierSection I) := by
  obtain ⟨L, s, hL⟩ := h.exists_line
  obtain ⟨a, b⟩ : (cartierLine I).Reg (cartierSection I) ∧
      ∀ x, I.stalk x = Ideal.span {cartierSection I x} :=
    Classical.epsilon_spec (p := fun p : X.Line × X.Raw =>
      p.1.Reg p.2 ∧ ∀ x, I.stalk x = Ideal.span {p.2 x}) ⟨(L, s), hL⟩
  exact ⟨a, b⟩

namespace Cuts

lemma regular (hs : Cuts I L s) (h : I.IsCartier) (x : X) :
    s x ∈ (X.Os x)⁰ :=
  (h.principal x).of_le_span (hs.stalk x).le

lemma top : Cuts (X := X) ⊤ 1 1 where
  reg := by intro x; exact LineBundle.regAt_one _ x
  stalk := by simp

lemma comap (hs : Cuts I L s) (f : Y ⟶ X) :
    Cuts (I.comap f) (f.lineMap L) (f.rawMap s) where
  reg := hs.reg.pull f
  stalk y := by rw [stalk_comap, hs.stalk, Ideal.map_span, Set.image_singleton, f.rawMap_apply]

lemma dvd_iff (hs : Cuts I L s) (ht : Cuts J M t) (x : X) :
    s x ∣ t x ↔ J.stalk x ≤ I.stalk x := by
  rw [hs.stalk, ht.stalk, Ideal.span_singleton_le_span_singleton]

lemma exists_quotient (hs : Cuts I L s) (ht : Cuts J M t) (h : I.IsCartier)
    (hle : J ≤ I) :
    ∃ u : X.Raw, (M / L).Reg u ∧ s * u = t ∧
      ∀ x, IsUnit (u x) ↔ J.stalk x = I.stalk x := by
  choose u hu using fun x => (hs.dvd_iff ht x).mpr (stalk_mono hle x)
  have he : s * u = t := funext fun x => (hu x).symm
  refine ⟨u, hs.reg.div (hs.regular h) ?_, he, ?_⟩
  · rw [he, mul_div_cancel]
    exact ht.reg
  · intro x
    rw [← (stalk_mono hle x).ge_iff_eq, hs.stalk, ht.stalk, hu x,
      span_le_mul_iff (hs.regular h x)]

lemma exists_iso (hs : Cuts I L s) (ht : Cuts I M t) (h : I.IsCartier) :
    ∃ u : X.Rawˣ, (M / L).Reg u.val ∧ s * u.val = t := by
  obtain ⟨u, hr, he, hu⟩ := hs.exists_quotient ht h le_rfl
  exact ⟨(Pi.isUnit_iff.mpr (fun x => (hu x).mpr rfl)).unit, hr, he⟩

lemma isomorphic (hs : Cuts I L s) (ht : Cuts I M t) (h : I.IsCartier) :
    L.Isomorphic M :=
  have ⟨u, hr, _⟩ := hs.exists_iso ht h
  ⟨u, by rw [← hr.eq_principal, div_mul_cancel]⟩

end Cuts

lemma cartierLine_top : (cartierLine (X := X) ⊤).Isomorphic 1 :=
  (cuts_cartier isCartier_top).isomorphic Cuts.top isCartier_top

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : (boundaryIdeal D).IsCartier) :
    Cuts (boundaryIdeal D) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

lemma le_boundaryIdeal_iff : I ≤ boundaryIdeal D ↔ D ⊆ I.support := by
  rw [boundaryIdeal, ← le_support_iff_le_vanishingIdeal]
  exact I.support.isClosed.closure_subset_iff

lemma boundaryIdeal_of_isClosed (hD : IsClosed D) :
    boundaryIdeal D = vanishingIdeal ⟨D, hD⟩ := by
  unfold boundaryIdeal
  congr 1
  ext x
  change x ∈ closure D ↔ x ∈ D
  rw [hD.closure_eq]

lemma coe_support_boundaryIdeal (D : Set X) :
    ((boundaryIdeal D).support : Set X) = closure D :=
  rfl

lemma mem_support_boundaryIdeal (hD : IsClosed D) {x : X} :
    x ∈ (boundaryIdeal D).support ↔ x ∈ D := by
  change x ∈ ((boundaryIdeal D).support : Set X) ↔ _
  rw [coe_support_boundaryIdeal, hD.closure_eq]

lemma boundaryIdeal_empty : boundaryIdeal (X := X) ∅ = ⊤ := by
  rw [boundaryIdeal_of_isClosed isClosed_empty]
  exact vanishingIdeal_bot

lemma boundaryLine_empty : (boundaryLine (X := X) ∅).Isomorphic 1 := by
  rw [boundaryLine, boundaryIdeal_empty]
  exact cartierLine_top

end OAI.NumberTheory.Vojta.Geometry
