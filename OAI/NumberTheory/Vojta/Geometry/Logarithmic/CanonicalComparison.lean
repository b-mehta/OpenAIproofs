module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced

/-!
# Comparisons of canonical bundles (statements)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

/-- Under smoothness, this says smooth of constant relative dimension. -/
def ConstRdim (f : X ⟶ S) : Prop := ∃ n, ∀ x, f.rdim x = n

structure CanonicalSpec : Prop where
  canonical_baseChange {X Y S T : Scheme.{0}} {p : Y ⟶ X} {q : T ⟶ S}
      {f : X ⟶ S} {g : Y ⟶ T} [Smooth f] :
    IsPullback p g f q → ConstRdim f →
      (canonical g).Isomorphic (p.lineMap (canonical f))
  canonical_precomp {X Y S : Scheme.{0}} (p : Y ⟶ X) [Etale p]
      {f : X ⟶ S} [Smooth f] :
    ConstRdim f →
      (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f))
  canonical_comp {X S T : Scheme.{0}} {f : X ⟶ S} {g : S ⟶ T}
      [Smooth f] [Smooth g] :
    ConstRdim f → ConstRdim g →
      (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g))
  canonical_etale {X S : Scheme.{0}} (f : X ⟶ S) [Etale f] :
    (canonical f).Isomorphic 1
  /-- Comparison section invertible wherever p is étale. -/
  discrepancy {k : Type} [Field k] {X Y : Scheme.{0}} (p : Y ⟶ X)
      {f : X ⟶ Sp k} [Smooth f] {D : Set X} :
    NC f D → SNC (p ≫ f) (p ⁻¹' D) →
    ConstRdim f → ConstRdim (p ≫ f) →
    ∃ s : Y.Raw,
      (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)).Reg s ∧
      ∀ y, p.EtaleAt y → IsUnit (s y)

lemma constRdim (f : X ⟶ S) [Smooth f] [PreconnectedSpace X] : ConstRdim f :=
  have ⟨_, e⟩ := f.isLocallyConstant_rdim.exists_eq_const
  ⟨_, congrFun e⟩

end OAI.NumberTheory.Vojta.Geometry
